import Lean
open Lean
/-! Check the declarations from our compiled files again in a fresh Std environment. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Base}] {}
  let built ← importModules #[{module := `SmallBands}] {}
  let mut additions : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for (name, info) in built.constants.toList do
    if !(base.constants.contains name) then
      if info.isUnsafe || info.isPartial then
        if (`ShortBands).isPrefixOf name && !name.toString.endsWith "._unsafe_rec" then
          throw (IO.userError s!"Unexpected unsafe declaration: {name}")
        continue
      if let .axiomInfo _ := info then
        throw (IO.userError s!"Unexpected axiom: {name}")
      if let .thmInfo _ := info then count := count+1
      additions := additions.insert name info
  let checked ← base.replay additions
  for n in [`ShortBands.deletion11, `ShortBands.deletion12, `ShortBands.deletion13, `ShortBands.deletion21, `ShortBands.deletion22, `ShortBands.deletion23, `ShortBands.deletion31, `ShortBands.deletion32, `ShortBands.deletion33] do
    unless checked.contains n && !base.contains n do
      throw (IO.userError s!"Missing theorem: {n}")
  IO.println s!"Lean kernel replay passed. {additions.size} declarations above Std, including {count} theorem declarations (including auxiliaries)."
