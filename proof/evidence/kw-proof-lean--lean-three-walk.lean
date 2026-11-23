import Lean
import KWThreeInputsUnconditional
open Lean Elab Command


run_cmd do
  let env ← getEnv
  let cases : Array (Array Name × Array Name) := #[
    (#[`KWThreeInputsUnconditional.minimum_target], #[`KWMinimumTargetThreeInputs.conditional_minimum_kw_target_three_inputs, `Input1Unconditional.core_lower_bound, `Input1Unconditional.interior_regularity, `Input2Unconditional.static_zero_annihilator, `Input2Unconditional.domain, `Input2DomainZeroAnnihilator055.hannihilator_of_dom, `Input2KnotRecovery.domain_at_data, `Input2KnotRecovery.domain_from_angular, `Input2BandTransfer.original_core_gap, `Input2ConeComparison.four_all_modes, `Input2ConeComparison.all_meridian_gap, `Input2AngularGraph.original_core_hardy, `Input3OrdinaryCalculusComplete.ordinary_calculus])]
  for (roots, required) in cases do
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    let mut todo := roots
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if (n.toString.splitOn "._cstage").length > 1 || (n.toString.splitOn "._spec").length > 1 then
        throwError m!"Unexpected compiler stage {n}"
      let some c := env.find? n | throwError m!"Missing transitive constant {n}"
      if c.isAxiom then
        axioms := axioms.insert n
        unless #[`propext, `Classical.choice, `Quot.sound].contains n do
          throwError m!"Unexpected axiom {n}"
      for u in c.type.getUsedConstants do todo := todo.push u
      if let some v := c.value? (allowOpaque := true) then
        for u in v.getUsedConstants do todo := todo.push u
    for n in required do
      unless seen.contains n do throwError m!"Missing proof supplier {n}"
    logInfo m!"{roots.toList}: reached={seen.size}; required={required.size}; missing=0; stages=0; axioms={axioms.toList}"
