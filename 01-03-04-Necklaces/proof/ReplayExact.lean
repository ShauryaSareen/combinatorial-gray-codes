import Lean
open Lean
/-! Check the declarations from our compiled files again in a fresh Std environment.
`Lean.Environment.replay` prints a harmless panic here: two modules own private helper equations with the same
short name, and the elaborator's name table objects. So this file talks to the kernel environment only. The code
follows `Lean/Replay.lean` of Lean 4.26.0 (Apache 2.0). Every declaration goes through `addDeclCore`. -/
structure Ctx where
  new : Std.HashMap Name ConstantInfo
structure St where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  ctors : NameSet := {}
  recs : NameSet := {}
abbrev M := ReaderT Ctx <| StateRefT St IO

def send (d : Declaration) : M Unit := do
  match (← get).env.addDeclCore 0 d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex => throw <| .userError <| (← (ex.toMessageData {}).toString)

mutual
partial def one (name : Name) : M Unit := do
  unless (← get).remaining.contains name do return
  modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
  let some ci := (← read).new[name]? | throw (IO.userError s!"unknown {name}")
  many ci.getUsedConstantsAsSet
  if (← get).pending.contains name then
    match ci with
    | .defnInfo i => send (.defnDecl i)
    | .thmInfo i => send (.thmDecl i)
    | .opaqueInfo i => send (.opaqueDecl i)
    | .axiomInfo _ => throw (IO.userError s!"axiom {name}")
    | .quotInfo _ => send .quotDecl
    | .ctorInfo i => modify fun s => { s with ctors := s.ctors.insert i.name }
    | .recInfo i => modify fun s => { s with recs := s.recs.insert i.name }
    | .inductInfo i =>
      let get! (n : Name) : M ConstantInfo := do
        let some c := (← read).new[n]? | throw (IO.userError s!"unknown {n}")
        return c
      let all ← i.all.mapM get!
      for o in all do
        modify fun s => { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
      let cs ← all.mapM fun c => do return (c, ← c.inductiveVal!.ctors.mapM get!)
      for (_, l) in cs do for c in l do many c.getUsedConstantsAsSet
      send (.inductDecl i.levelParams i.numParams
        (cs.map fun (c, l) => { name := c.name, type := c.type, ctors := l.map fun d => { name := d.name, type := d.type } }) false)
    modify fun s => { s with pending := s.pending.erase name }
partial def many (names : NameSet) : M Unit := do
  for n in names do one n
end

def go (names : NameSet) : M Unit := do
  for n in names do one n
  -- constructors and recursors must equal the ones the kernel generated from the inductive types
  for c in (← get).ctors do
    match (← get).env.find? c, (← read).new[c]? with
    | some (.ctorInfo a), some (.ctorInfo b) => unless a == b do throw (IO.userError s!"constructor {c}")
    | _, _ => throw (IO.userError s!"constructor {c}")
  for c in (← get).recs do
    match (← get).env.find? c, (← read).new[c]? with
    | some (.recInfo a), some (.recInfo b) => unless a == b do throw (IO.userError s!"recursor {c}")
    | _, _ => throw (IO.userError s!"recursor {c}")

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Base}] {}
  let built ← importModules #[{module := `Exact}] {}
  let mut additions : Std.HashMap Name ConstantInfo := {}
  let mut names : NameSet := {}
  let mut count := 0
  let mut skipped := 0
  for (name, info) in built.constants.toList do
    if !(base.constants.contains name) then
      if info.isUnsafe || info.isPartial then
        if !name.toString.endsWith "._unsafe_rec" then
          throw (IO.userError s!"Unexpected unsafe declaration: {name}")
        skipped := skipped+1
        continue
      if let .axiomInfo _ := info then
        throw (IO.userError s!"Unexpected axiom: {name}")
      if let .thmInfo _ := info then count := count+1
      additions := additions.insert name info
      names := names.insert name
  let ((), s) ← ((go names).run { new := additions }).run { env := base.toKernelEnv, remaining := names }
  for (n, i) in additions.toList do
    let some j := s.env.find? n | throw (IO.userError s!"Not replayed: {n}")
    unless i.type == j.type do throw (IO.userError s!"Statement changed: {n}")
  for n in [`DD.propertyS,`W1.constructive,`W1.literal_classification,`W1.corner_iff,`W1.interface_iff,`W1.liftPath,`W1.liftRing,`Opus02.two_widest,`W1.thirdBand,`W1.firstThree,`Exact.one,`Exact.two,`Exact.binaryBands,`Exact.thresholdBands,`W1.pathsFromLift,`Opus02.fineBands,`W1.evenBands,`W1.widestLevels,`W1.everyAlphabet,`Board4.band_three,`Board4.fine_path_exists,`Board4.add_pairs,`Board4.switch_two,`W1.fine_three,`Fine15.cycle,`W1.fine_third,`W1.thirdLevels,`Exact.pathLift,`Exact.cycleLift,`Exact.everyBase] do
    unless (s.env.find? n).isSome && !base.contains n do
      throw (IO.userError s!"Missing theorem: {n}")
    IO.println s!"Replayed {n}"
  IO.println s!"Excluded {skipped} compiler-generated unsafe recursion helpers."
  IO.println s!"Lean kernel replay passed. {additions.size} declarations above Std, including {count} theorem declarations (including auxiliaries)."
