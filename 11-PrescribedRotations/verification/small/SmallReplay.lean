import Lean
open Lean
/-! Check the declarations from our compiled files again in a fresh Std environment. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Base}] {}
  let built ← importModules #[{module := `Instances}] {}
  let mut additions : Std.HashMap Name ConstantInfo := {}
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
  let checked ← base.replay additions
  for n in [`SmallTwo.band_5_1, `SmallTwo.band_5_2, `SmallTwo.band_7_1, `SmallTwo.band_7_2, `SmallTwo.band_7_3, `SmallTwo.band_9_1, `SmallTwo.band_9_2, `SmallTwo.band_9_3, `SmallTwo.band_9_4] do
    unless checked.contains n && !base.contains n do
      throw (IO.userError s!"Missing theorem: {n}")
    IO.println s!"Replayed {n}"
  IO.println s!"Excluded {skipped} compiler-generated unsafe recursion helpers."
  IO.println s!"Lean kernel replay passed. {additions.size} declarations above Std, including {count} theorem declarations (including auxiliaries)."
