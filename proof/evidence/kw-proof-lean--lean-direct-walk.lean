import Lean
import KWScalarReviewGoal
import KWExistentialMinimum

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := #[`KWPrescribedMinimum.prescribed_minimum, `KWScalarUniqueness.prescribed_minimum,
    `KWScalarReview.exists_valid_scalar_minimum_kw_target, `KWExistentialSource.exists_valid_scalar_minimum_kw_target]
  let some goal := env.find? roots[2]! | throwError "original goal absent"
  let some direct := env.find? roots[3]! | throwError "direct goal absent"
  unless goal.type == direct.type do throwError "stored existential types differ"
  let some angularOwner := env.getModuleIdxFor? `KWAngularOperator.spatialConnectionIndex |
    throwError "the repaired angular declaration has no defining module"
  logInfo m!"KWAngularOperator.spatialConnectionIndex owner={env.header.moduleNames[angularOwner.toNat]!}"
  for root in roots do
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    let mut todo := #[root]
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError m!"{root}: missing transitive constant {n}"
      if (n.toString.splitOn "._cstage").length > 1 || (n.toString.splitOn "._spec").length > 1 then
        throwError m!"{root}: compiler auxiliary {n}"
      if let .str _ s := n then
        if #["E1BddSmooth","E2a480","E2b480","E2c480"].contains s then throwError m!"{root}: reached {n}"
      if c.isAxiom then
        unless #[`propext,`Classical.choice,`Quot.sound].contains n do throwError m!"{root}: axiom {n}"
        axioms := axioms.insert n
      for dep in c.type.getUsedConstants do todo := todo.push dep
      if let some value := c.value? (allowOpaque := true) then
        for dep in value.getUsedConstants do todo := todo.push dep
    unless axioms.size == 3 && seen.contains `KWThreeInputsUnconditional.minimum_target do
      throwError m!"{root}: unexpected axioms or missing original KW theorem"
    let mut owners : Std.HashMap String Nat := {}
    for n in seen.toList do
      if let some i := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[i.toNat]!.toString
        if #["Review233","ReviewSeam188","Seam268","RevEuclid147","ReviewSplit355R","RevCtl499",
             "Review357R","ReviewSmooth446R","Seam340R","Review321","CAngularOperator","CAngularOperatorInterface"].contains m then
          owners := owners.insert m (owners.getD m 0 + 1)
    logInfo m!"{root}: reached={seen.size}, axioms={axioms.toList}, targeted owners={owners.toList}"
  logInfo "Stored existential types equal."

