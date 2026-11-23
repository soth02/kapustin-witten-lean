import Lean
import KWReferenceCurvatureGoal

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for root in #[`KWReferenceCurvature.exists_valid_scalar_minimum_kw_target, `KWReferenceCurvature.reference_with_error] do
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    let mut todo := #[root]
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError m!"{root}: missing {n}"
      if (n.toString.splitOn "._cstage").length > 1 || (n.toString.splitOn "._spec").length > 1 then
        throwError m!"{root}: auxiliary {n}"
      if let .str _ s := n then
        if #["E1BddSmooth","E2a480","E2b480","E2c480"].contains s then throwError m!"{root}: legacy assumption {n}"
      if c.isAxiom then
        unless #[`propext,`Classical.choice,`Quot.sound].contains n do throwError m!"{root}: axiom {n}"
        axioms := axioms.insert n
      for ref in c.type.getUsedConstants do todo := todo.push ref
      if let some value := c.value? (allowOpaque := true) then
        for ref in value.getUsedConstants do todo := todo.push ref
    unless axioms.size == 3 do throwError m!"{root}: expected all three standard axioms"
    for n in #[`KWExistentialSource.reference,`KWAdjointCurvature.minimum_target,`KWAdjointCurvature.diagonal,
        `KWAdjointCurvature.physical_acceleration,`KWAdjointCurvature.annihilator_of_acceleration,
        `Input2AngularSAActual539.actual_angular_selfAdjoint,`KWA3WeakExistence.conditional_weak_solution,
        `Input3OrdinaryCalculusComplete.ordinary_calculus,`KWNonlinearStability.physical] do
      unless seen.contains n do throwError m!"{root}: required supplier absent {n}"
    for n in #[`Input2Unconditional.domain,`Input2Unconditional.static_zero_annihilator,
        `Input2ActualDomain.DomainPackage,`Input2ActualDomain.closure_selfAdjoint,`Input2ActualDomain.domain_of_defects,
        `Input2ActualDomain.defect,`Input2ActualDomain.conjugate_defect,`Input2ActualDomain.adjoint_conjugate,
        `Input2ActualDomain.zero_of_knot_masses,`Input2KnotRecovery.mass_from_angular,`Input2KnotRecovery.bochner_defect,
        `Input2DomainZeroAnnihilator055.hannihilator_of_dom,`KWThreeInputsUnconditional.minimum_target,
        `KWNonlinearStability.minimum_target,`KWNonlinearStability.solution_error,`KWScalarUniqueness.eq_on_half_space,
        `ScalarPrescribedDilation049.prescribed_scalar_of_joint_witness,`KWPoisson.pointwise,`KWScalarBox.classical_of_weak] do
      if seen.contains n then throwError m!"{root}: excluded supplier reached {n}"
    if root == `KWReferenceCurvature.reference_with_error then
      for n in #[`KWReferenceCurvature.error_of_minimum,`KWNonlinearStability.physicalOutput,
          `KWMinimumTarget.good_is_competitor] do
        unless seen.contains n do throwError m!"{root}: missing error supplier {n}"
    let mut owners : Std.HashMap String Nat := {}
    for n in seen.toList do
      if let some idx := env.getModuleIdxFor? n then
        let mod := env.header.moduleNames[idx.toNat]!.toString
        if #["Review233","ReviewSeam188","Seam268","RevEuclid147","ReviewSplit355R","RevCtl499"].contains mod then
          owners := owners.insert mod (owners.getD mod 0 + 1)
    logInfo m!"{root}: declarations={seen.size}, axioms={axioms.toList}, rehomed owners={owners.toList}, hDOM excluded"

