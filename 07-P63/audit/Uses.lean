import Final
import Lean
open Lean
/-- Does the proof of `root` use any of the listed constants, directly or not? -/
partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: t => if seen.contains n then reach env t seen else
      match env.find? n with
      | none => reach env t (seen.insert n)
      | some i => reach env (i.getUsedConstantsAsSet.toList ++ t) (seen.insert n)
run_cmd do
  let env ← getEnv
  let s := reach env [``P63.answer, ``P63.answerExact, ``P63.symmetricAnswer, ``P63.prescribedAnswer, ``P63.prescribedSymmetry_six] {}
  for n in [``Star.starLift, ``StarLift.cyclicLift, `Polygon.table, `Voltage.joined, ``P63.D.quotient_cycle, ``P63.layer_laceability, ``P63.supportedLaceability, ``Four.allStarts, ``P63.Q.quotientLift] do
    logInfo m!"{n}: {s.contains n}"
