import Lean
open Lean
/-! Staged kernel replay. For module `M`, load only its imports, then send every declaration
of `M` through Lean's kernel again. Run for all modules in dependency order, this covers the
whole development above the Lean distribution. New axioms are rejected. Every theorem is
also checked to depend on no axioms but the three standard ones. -/
def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for a in args do
    let mod := a.toName
    let built ← importModules #[{module := mod}] {}
    let some idx := built.getModuleIdx? mod | throw (IO.userError s!"no module {mod}")
    let data := built.header.moduleData[idx.toNat]!
    let base ← importModules data.imports {}
    let mut additions : Std.HashMap Name ConstantInfo := {}
    let mut thms := 0
    let mut skipped := 0
    let mut shared := 0
    for (name, info) in data.constNames.zip data.constants do
      if let some old := base.constants.find? name then
        -- two modules may generate the same private helper; it was replayed with the import
        unless old.type == info.type && old.value? (allowOpaque := true) == info.value? (allowOpaque := true) do
          throw (IO.userError s!"{mod}: {name} differs from the copy in an import")
        shared := shared + 1
        continue
      if info.isUnsafe || info.isPartial then
        unless name.toString.endsWith "._unsafe_rec" do
          throw (IO.userError s!"{mod}: unexpected unsafe declaration {name}")
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := info then throw (IO.userError s!"{mod}: new axiom {name}")
      if let .thmInfo _ := info then
        thms := thms + 1
        let (_, s) := ((CollectAxioms.collect name).run built).run {}
        for ax in s.axioms do
          unless standard.contains ax do
            throw (IO.userError s!"{mod}: {name} uses axiom {ax}")
      additions := additions.insert name info
    let _ ← base.replay additions
    IO.println s!"replayed {mod}: {additions.size} declarations, {thms} theorems, {skipped} compiler helpers skipped, {shared} shared with imports"
