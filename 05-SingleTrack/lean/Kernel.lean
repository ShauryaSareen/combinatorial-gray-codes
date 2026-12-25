import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Foundation06}] {}
  let built ← importModules (args.toArray.map fun n => {module := n.toName}) {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  let mut skipped := 0
  for (n, info) in built.constants.toList do
    unless base.constants.contains n do
      if info.isUnsafe || info.isPartial then
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := info then throw (IO.userError s!"new axiom: {n}")
      if let .thmInfo _ := info then count := count+1
      for used in (info.type.getUsedConstants ++ ((info.value? (allowOpaque:=true)).map (fun e => e.getUsedConstants)).getD #[]) do
        if [`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat,`Lean.trustCompiler].contains used then
          throw (IO.userError s!"forbidden dependency in {n}: {used}")
      decls := decls.insert n info
  let checked ← base.replay decls
  for (name, info) in decls do
    if let .thmInfo _ := info then
      unless checked.contains name do throw (IO.userError s!"missing theorem {name}")
  if count == 0 then throw (IO.userError "empty audit")
  IO.println s!"Replay passed {args}: {decls.size} safe declarations, {count} theorem declarations (including generated helpers); skipped {skipped} unsafe/partial compiler declarations"
