import Lean
open Lean
/-! Check the declarations from our compiled files again in a fresh Std environment. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Base}] {}
  let built ← importModules #[{module := `X09}] {}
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
  for n in [`Opus02.two_widest,`Dispatch.protectedBase, `BandFault.robustCore,`BandFault.uniquePair,
    `BandSwitch.optimalChoices, `BandSwitch.universal_of_tags, `BandSwitch.universal_dyadic,
    `BandProfile.profile, `OddOrbit.distance, `BandFlow.hitCap, `Ladder.allBands,`BandFault.parityNecessary] do
    unless checked.contains n && !base.contains n do
      throw (IO.userError s!"Missing theorem: {n}")
    IO.println s!"Replayed {n}"
  IO.println s!"Excluded {skipped} compiler-generated unsafe recursion helpers."
  IO.println s!"Lean kernel replay passed. {additions.size} declarations above Std, including {count} theorem declarations (including auxiliaries)."
