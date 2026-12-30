import Lean
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some nm := args.head? | throw (IO.userError "module name missing")
  let deps := (args.drop 1).toArray.map fun s => {module := s.toName : Import}
  let base ← importModules (deps.push {module := "Foundation08".toName}) {}
  let built ← importModules #[{module := nm.toName}] {}
  let mut additions : Std.HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if !(base.constants.contains name) then
      if info.isUnsafe || info.isPartial then
        if !name.toString.endsWith "._unsafe_rec" then
          throw (IO.userError s!"Unexpected unsafe declaration: {name}")
        continue
      if let .axiomInfo _ := info then throw (IO.userError s!"Unexpected axiom: {name}")
      additions := additions.insert name info
  let checked ← base.replay additions
  let targets := if nm == "Theorem8" then ["Edits.theorem8","Edits.limit8"] else if nm == "OneFifth" then ["Line.Gap.oneFifth"] else []
  for s in targets do
    unless checked.contains s.toName && !base.contains s.toName do
      throw (IO.userError s!"Missing theorem: {s}")
  IO.println s!"Checked {nm} / {additions.size}"
