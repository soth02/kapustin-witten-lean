# Spatial domain (hDOM)

The direct scalar construction supplies the datum. The three-input minimum obtains its zero annihilator by identifying the domain of the spatial adjoint.

The corrected direct proof walk reaches 174,922 declarations, uses the three standard axioms and checks the same stored existential type. The three-input proof walk also checks the named domain, coercivity and ordinary-calculus suppliers.

**Accepted on the corrected path.** Review 4321 accepted the direct same-datum theorem on its corrected build path, resolving the two endpoint-specific objections in 4320. The decision inherits the shared base’s status. The single-project build, individual supplier approvals and the owner’s interpretation and R3 decisions remain separate.

```mermaid
flowchart LR
  n0["One datum satisfies the original goal"]
  n1["Construct the reference scalar"]
  n2["Verify the two-knot geometry"]
  n3["Apply the three-input minimum"]
  n4["Input 1 · bound the static core"]
  n5["hReg · interior regularity"]
  n6["Input 2 · eliminate the spacetime annihilator"]
  n7["hDOM · identify the spatial adjoint domain"]
  n8["Control both knots for positive defects"]
  n9["Join the two estimates with ordinary calculus"]
  n10["Input 3 · ordinary boundary calculus"]
  n11["Assemble the quantified minimum"]
  n1 --> n0
  n2 --> n0
  n3 --> n0
  n4 --> n3
  n6 --> n3
  n9 --> n3
  n5 --> n4
  n7 --> n6
  n8 --> n7
  n10 --> n9
  n11 --> n9
```

## One datum satisfies the original goal

`KWExistentialSource.exists_valid_scalar_minimum_kw_target`

Take u and its ScalarData proof from reference. Use withScalar u as the witness, prove its geometry valid and apply the three-input minimum to the same datum. Lean compared the stored type with the historical existential.

[Corrected direct existential](../lean/KWExistentialMinimum.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean)

```mermaid
flowchart LR
  n0["Obtain a scalar and its ScalarData proof"]
  n1["Use that scalar in the reference datum"]
  n2["Apply geometric validity to the witness"]
  n3["Specialize the three-input minimum to it"]
  n4["Introduce one witness with all three properties"]
  n0 --> n1
  n1 --> n2
  n1 --> n3
  n2 --> n4
  n3 --> n4
  n0 --> n4
```

- [Obtain a scalar and its ScalarData proof](../lean/KWExistentialMinimum.lean#L8-L10) · lines 8–10
- [Use that scalar in the reference datum](../lean/KWExistentialMinimum.lean#L10-L11) · lines 10–11
- [Apply geometric validity to the witness](../lean/KWExistentialMinimum.lean#L10-L11) · lines 10–11
- [Specialize the three-input minimum to it](../lean/KWExistentialMinimum.lean#L10-L11) · lines 10–11
- [Introduce one witness with all three properties](../lean/KWExistentialMinimum.lean#L8-L11) · lines 8–11

## Construct the reference scalar

`KWExistentialSource.reference`

Solve the Dirichlet problem on boxes, pass to a weak solution on the half-space and recover the classical equation with a signed test. The resulting u on the reference geometry satisfies smoothness, the scalar equation S1, the global logarithmic bound S2 and the compact ordinary-boundary limit S3. The direct existential takes u and its ScalarData proof from the same existential elimination.

[Rebuilt direct reference scalar](../lean/KWExistentialReference.lean) · [Rebuilt positive-test proof](../lean/KWPositiveWeakTest.lean) · [Corrected direct existential](../lean/KWExistentialMinimum.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean)

```mermaid
flowchart LR
  n0["Solve the weak Dirichlet problem on boxes"]
  n1["Gain interior regularity on each box"]
  n2["Recover the classical box equation"]
  n3["Pass from boxes to a half-space solution"]
  n4["Bootstrap the half-space solution to smoothness"]
  n5["Identify the Laplacian by two signed tests"]
  n6["Recover the pointwise scalar equation"]
  n7["Package smoothness, equation, bounds and barriers"]
  n0 --> n1
  n1 --> n2
  n5 --> n2
  n2 --> n3
  n3 --> n4
  n3 --> n6
  n4 --> n6
  n5 --> n6
  n4 --> n7
  n6 --> n7
  n3 --> n7
```

- [Solve the weak Dirichlet problem on boxes](../lean/KWExistentialReference.lean#L11-L16) · lines 11–16
- [Gain interior regularity on each box](../lean/KWExistentialReference.lean#L14-L20) · lines 14–20
- [Recover the classical box equation](../lean/KWExistentialReference.lean#L19-L22) · lines 19–22
- [Pass from boxes to a half-space solution](../lean/KWExistentialReference.lean#L25-L28) · lines 25–28
- [Bootstrap the half-space solution to smoothness](../lean/KWExistentialReference.lean#L27-L29) · lines 27–29
- [Identify the Laplacian by two signed tests](../lean/KWPositiveWeakTest.lean#L61-L71) · lines 61–71
- [Recover the pointwise scalar equation](../lean/KWExistentialReference.lean#L33-L38) · lines 33–38
- [Package smoothness, equation, bounds and barriers](../lean/KWExistentialReference.lean#L36-L38) · lines 36–38

## Verify the two-knot geometry

`KWDataExist212.withScalar_valid`

Replacing only the scalar field of the admissible two-knot datum preserves its geometry. The fixture supplies ValidData (withScalar u) for every u. The separate scalar proof supplies the equation and bounds for the chosen u.

[Reference datum and geometry proof](../lean/Core212.lean) · [Corrected direct existential](../lean/KWExistentialMinimum.lean) · [Explicit two-knot fixture and its validity](../lean/AdmissibleDataFixture.lean)

```mermaid
flowchart LR
  n0["Verify smooth, compactly supported profiles"]
  n1["Check both planar cutoff conditions"]
  n2["Check the height transition bands"]
  n3["Assemble validity for the two-knot geometry"]
  n4["Replace the scalar field in the fixture"]
  n5["Retain validity for the chosen scalar"]
  n0 --> n3
  n1 --> n3
  n2 --> n3
  n4 --> n5
  n3 --> n5
```

- [Verify smooth, compactly supported profiles](../lean/AdmissibleDataFixture.lean#L81-L82) · lines 81–82
- [Check both planar cutoff conditions](../lean/AdmissibleDataFixture.lean#L83-L88) · lines 83–88
- [Check the height transition bands](../lean/AdmissibleDataFixture.lean#L89-L94) · lines 89–94
- [Assemble validity for the two-knot geometry](../lean/AdmissibleDataFixture.lean#L77-L94) · lines 77–94
- [Replace the scalar field in the fixture](../lean/Core212.lean#L12-L14) · lines 12–14
- [Retain validity for the chosen scalar](../lean/Core212.lean#L26-L28) · lines 26–28

## Apply the three-input minimum

`KWThreeInputsUnconditional.minimum_target`

Supply the core lower bound and zero annihilator to minimum_target_from_first_two. Its result is MinimumKWTarget d. The enclosing existential establishes the validity and scalar premises for its specific d.

[Minimum theorem with its three inputs](../lean/KWThreeInputsUnconditional.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean) · [Verified three-input suppliers](../proof/evidence/kw-proof-lean--lean-three-walk.lean)

## Input 1 · bound the static core

`Input1Unconditional.core_lower_bound`

Interior regularity gives a smooth representative for a spatial kernel field. Its five projections vanish. The compact-error estimate, zero kernel and symmetry give the unweighted core bound. Lean also supplies the proved charge-two exclusion on [1/2, 3/2] to the kernel theorem. The even-six proof ignores this argument and the odd-six wrapper drops it.

[Input 1 core lower bound](../lean/Input1UnconditionalCoercivity.lean) · [Minimum theorem with its three inputs](../lean/KWThreeInputsUnconditional.lean) · [First-order lower bound consuming hReg](../lean/Input1FirstOrderComplete.lean)

```mermaid
flowchart LR
  regular["Supply interior regularity"]
  sectors["Show all five spatial kernel projections vanish"]
  compact["Obtain the compact-error estimate"]
  result["Combine zero kernel, compactness and symmetry"]
  exclude["Prove the charge-two Taubes interval exclusion"]
  regular --> sectors
  sectors --> result
  compact --> result
  regular --> exclude
  exclude -. passed as an argument .-> sectors
```

- [Supply interior regularity](../lean/Input1UnconditionalRegularity.lean#L13-L18) · lines 13–18
- [Show all five spatial kernel projections vanish](../lean/KerRealSectorAssemblyStations174.lean#L45-L54) · lines 45–54
- [Obtain the compact-error estimate](../lean/CoreTFromStepC3OnS705.lean#L42-L49) · lines 42–49
- [Combine zero kernel, compactness and symmetry](../lean/Input1LowerBound.lean#L17-L22) · lines 17–22
- [Prove the charge-two Taubes interval exclusion](../lean/Input1FirstOrderComplete.lean#L9-L14) · lines 9–14

The dotted arrow records a Lean argument. The solid arrows trace the mathematical steps. [Even-six proof](../lean/KerRealEvenSixOriginal209.lean#L24) · [Odd-six wrapper](../lean/KerRealStationsWithoutOddSix1646.lean#L34)

## hReg · interior regularity

`Input1Unconditional.interior_regularity`

For any finite rank, an elliptic first-order system with constant principal coefficients and smooth potential has a smooth representative for each locally square-integrable weak solution on the open spatial half-space. Localized Fourier decay gives the representative. The core lower-bound theorem takes this proved assertion as its hReg argument.

[Input 1 interior regularity proof](../lean/Input1UnconditionalRegularity.lean) · [Original interior regularity assertion](../lean/KerRealA1InteriorRegularityImport759.lean) · [First-order lower bound consuming hReg](../lean/Input1FirstOrderComplete.lean) · [Input 1 core lower bound](../lean/Input1UnconditionalCoercivity.lean)

```mermaid
flowchart LR
  n0["Localize with a test cutoff"]
  n1["Prove rapid Fourier decay"]
  n2["Bound the weighted Fourier moments"]
  n3["Reconstruct the smooth local field"]
  n4["Glue local representatives on the half-space"]
  n0 --> n1
  n1 --> n2
  n2 --> n3
  n3 --> n4
```

- [Localize with a test cutoff](../lean/Input1UnconditionalRegularity.lean#L16-L17) · lines 16–17
- [Prove rapid Fourier decay](../lean/Input1UnconditionalRegularity.lean#L17-L18) · lines 17–18
- [Bound the weighted Fourier moments](../lean/Input1UnconditionalRegularity.lean#L18-L20) · lines 18–20
- [Reconstruct the smooth local field](../lean/Input1UnconditionalRegularity.lean#L19-L21) · lines 19–21
- [Glue local representatives on the half-space](../lean/Input1UnconditionalRegularity.lean#L13-L21) · lines 13–21

## Input 2 · eliminate the spacetime annihilator

`Input2Unconditional.static_zero_annihilator`

Apply hannihilator_of_dom to the domain theorem for d. For every valid scalar datum this rules out a nonzero vector annihilating the spacetime core outputs.

[Spatial domain and zero annihilator](../lean/Input2UnconditionalDomain.lean) · [Verified three-input suppliers](../proof/evidence/kw-proof-lean--lean-three-walk.lean) · [From the spatial domain to the spacetime annihilator](../lean/Input2DomainZeroAnnihilator055.lean)

```mermaid
flowchart LR
  n0["Supply the domain theorem for this datum"]
  n1["Choose the self-adjoint realization"]
  n2["Identify the adjoint and obtain symmetry"]
  n3["Deduce zero spacetime annihilator"]
  n0 --> n1
  n1 --> n2
  n2 --> n3
```

- [Supply the domain theorem for this datum](../lean/Input2UnconditionalDomain.lean#L17-L19) · lines 17–19
- [Choose the self-adjoint realization](../lean/Input2DomainZeroAnnihilator055.lean#L26-L27) · lines 26–27
- [Identify the adjoint and obtain symmetry](../lean/Input2DomainZeroAnnihilator055.lean#L27-L29) · lines 27–29
- [Deduce zero spacetime annihilator](../lean/Input2DomainZeroAnnihilator055.lean#L28-L30) · lines 28–30

## hDOM · identify the spatial adjoint domain

`Input2Unconditional.domain`

Supply the original angular graph, its 3/4 gap and a Hardy estimate to domain_at_data. The resulting DomainPackage gives a self-adjoint realization extending the core, with domain equal to the adjoint domain for the scalar datum.

[Spatial domain and zero annihilator](../lean/Input2UnconditionalDomain.lean) · [Positive-defect mass at both knots](../lean/Input2KnotPhysicalCriterion.lean) · [Self-adjoint realization and its domain](../lean/Input2ActualDomain.lean) · [From two defect masses to the spatial domain](../lean/Input2KnotDefectMass.lean)

```mermaid
flowchart LR
  n0["Choose the physical angular graph"]
  n1["Supply the ¾ angular gap"]
  n2["Bound the inverse-height angular norm"]
  n3["Bound the mass at knot 0"]
  n4["Bound the mass at knot 1"]
  n5["Take one radius for both knots"]
  n6["Force the positive defect to vanish"]
  n7["Recover the spatial domain package"]
  n0 --> n1
  n0 --> n2
  n1 --> n3
  n2 --> n3
  n1 --> n4
  n2 --> n4
  n3 --> n5
  n4 --> n5
  n5 --> n6
  n6 --> n7
```

- [Choose the physical angular graph](../lean/Input2UnconditionalDomain.lean#L12-L13) · lines 12–13
- [Supply the ¾ angular gap](../lean/Input2UnconditionalDomain.lean#L13-L15) · lines 13–15
- [Bound the inverse-height angular norm](../lean/Input2UnconditionalDomain.lean#L13-L15) · lines 13–15
- [Bound the mass at knot 0](../lean/Input2KnotPhysicalCriterion.lean#L82-L85) · lines 82–85
- [Bound the mass at knot 1](../lean/Input2KnotPhysicalCriterion.lean#L82-L85) · lines 82–85
- [Take one radius for both knots](../lean/Input2KnotPhysicalCriterion.lean#L84-L87) · lines 84–87
- [Force the positive defect to vanish](../lean/Input2KnotDefectMass.lean#L20-L27) · lines 20–27
- [Recover the spatial domain package](../lean/Input2KnotDefectMass.lean#L43-L45) · lines 43–45

## Control both knots for positive defects

`Input2KnotRecovery.mass_from_angular`

The intervening domain_at_data and domain_from_angular use the knot-mass criterion. For T* u = i u, angular estimates give finite inverse-radius mass at each knot. The criterion yields vanishing of the deficiency spaces and hence the spatial domain result.

[Positive-defect mass at both knots](../lean/Input2KnotPhysicalCriterion.lean) · [From two defect masses to the spatial domain](../lean/Input2KnotDefectMass.lean) · [Self-adjoint realization and its domain](../lean/Input2ActualDomain.lean)

```mermaid
flowchart LR
  n0["Pick a radius with a small multiplier"]
  n1["Extend the angular Hardy bound by closure"]
  n2["Build the bounded multiplier family"]
  n3["Extend the weak identity to the closed graph"]
  n4["Apply the radial inverse-mass estimate"]
  n5["Transfer the estimate to the physical knot"]
  n0 --> n2
  n1 --> n2
  n2 --> n3
  n3 --> n4
  n2 --> n4
  n4 --> n5
```

- [Pick a radius with a small multiplier](../lean/Input2KnotPhysicalCriterion.lean#L55-L61) · lines 55–61
- [Extend the angular Hardy bound by closure](../lean/Input2KnotPhysicalCriterion.lean#L60-L63) · lines 60–63
- [Build the bounded multiplier family](../lean/Input2KnotPhysicalCriterion.lean#L62-L67) · lines 62–67
- [Extend the weak identity to the closed graph](../lean/Input2KnotPhysicalCriterion.lean#L73-L77) · lines 73–77
- [Apply the radial inverse-mass estimate](../lean/Input2KnotPhysicalCriterion.lean#L73-L77) · lines 73–77
- [Transfer the estimate to the physical knot](../lean/Input2KnotPhysicalCriterion.lean#L68-L75) · lines 68–75

## Join the two estimates with ordinary calculus

`Input3OrdinaryCalculusComplete.minimum_target_from_first_two`

Pass the two supplied hypotheses and the proved ordinary_calculus theorem to the original conditional three-input theorem. Its conclusion preserves the full minimum.

[Ordinary-calculus consumer](../lean/Input3OrdinaryCalculusConsumer.lean) · [Minimum theorem with its three inputs](../lean/KWThreeInputsUnconditional.lean)

## Input 3 · ordinary boundary calculus

`Input3OrdinaryCalculusComplete.ordinary_calculus`

For 0 < ν < 1/4, ordinary_of_rows gives the ordinary boundary estimates from separated-source local estimates on the physical patches. The minimum uses this third input at its selected weight.

[Ordinary calculus for every weight](../lean/Input3OrdinaryCalculusComplete.lean) · [Ordinary-calculus consumer](../lean/Input3OrdinaryCalculusConsumer.lean) · [Weak branch to Good correction](../lean/A3BranchGood.lean) · [Separated-source estimates for both local rows](../lean/Input3SeparatedLocalRows.lean) · [From the local rows to ordinary calculus](../lean/Input3MaskedStationTransfer.lean)

```mermaid
flowchart LR
  n0["Separate the source from the patch"]
  n1["Bound the separated-source rows"]
  n2["Bound the remote jump contribution"]
  n3["Combine both estimates on one tail"]
  n4["Turn the two rows into local state bounds"]
  n5["Transfer to ordinary calculus at every weight"]
  n0 --> n1
  n0 --> n2
  n1 --> n3
  n2 --> n3
  n3 --> n4
  n4 --> n5
```

- [Separate the source from the patch](../lean/Input3SeparatedLocalRows.lean#L9-L12) · lines 9–12
- [Bound the separated-source rows](../lean/Input3SeparatedLocalRows.lean#L12-L13) · lines 12–13
- [Bound the remote jump contribution](../lean/Input3SeparatedLocalRows.lean#L12-L14) · lines 12–14
- [Combine both estimates on one tail](../lean/Input3SeparatedLocalRows.lean#L15-L18) · lines 15–18
- [Turn the two rows into local state bounds](../lean/Input3MaskedStationTransfer.lean#L85-L88) · lines 85–88
- [Transfer to ordinary calculus at every weight](../lean/Input3OrdinaryCalculusComplete.lean#L10-L13) · lines 10–13

## Assemble the quantified minimum

`KWMinimumTargetThreeInputs.conditional_minimum_kw_target_three_inputs`

Supply the actual small interior smoothing theorem to the four-input assembly. The resulting minimum chooses ε, C, ρ and r with Cρ ≤ r before the amplitude. Each sufficiently small bend has valid geometry, a Good correction and agreement of all competitors in the fixed unweighted ball.

[Original conditional three-input theorem](../lean/MinimumTargetThreeInputs.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean) · [Four-input minimum and its scalar Schauder supplier](../lean/MinimumTargetFourInputs.lean)

```mermaid
flowchart LR
  n0["Supply core coercivity at valid scalar data"]
  n1["Supply the static zero annihilator"]
  n2["Supply ordinary calculus at every weight"]
  n3["Invoke the small interior smoothing theorem"]
  n4["Supply the classical scalar Schauder estimate"]
  n5["Assemble the minimum from the analytic inputs"]
  n0 --> n5
  n1 --> n5
  n2 --> n5
  n3 --> n5
  n4 --> n5
```

- [Supply core coercivity at valid scalar data](../lean/MinimumTargetThreeInputs.lean#L17-L19) · lines 17–19
- [Supply the static zero annihilator](../lean/MinimumTargetThreeInputs.lean#L20-L21) · lines 20–21
- [Supply ordinary calculus at every weight](../lean/MinimumTargetThreeInputs.lean#L22-L24) · lines 22–24
- [Invoke the small interior smoothing theorem](../lean/MinimumTargetThreeInputs.lean#L25-L26) · lines 25–26
- [Supply the classical scalar Schauder estimate](../lean/MinimumTargetFourInputs.lean#L26-L28) · lines 26–28
- [Assemble the minimum from the analytic inputs](../lean/MinimumTargetFourInputs.lean#L19-L28) · lines 19–28
