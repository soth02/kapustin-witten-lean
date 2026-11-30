# Adjoint curvature

A scalar on the reference two-knot geometry supplies the datum. A curvature inequality for the physical adjoint supplies the zero-annihilator step of the minimum.

The corrected proof walk reaches 174,822 declarations, uses the three standard axioms and bypasses the named spatial hDOM providers. It uses the same charge-one estimates at the knots and obtains symmetry on the full adjoint domain by polarization. Physical residual stability enters through fixed-radius uniqueness. The separate error-bound theorem is a further result.

**Partial theorem admission.** Review 4325 verified the existential and its error estimate. Review 4327 accepted the corrected path for both. The coordinator found the new provenance report still needs to be bound to the theorem review. The adjoint-curvature supplier remains partial (4324). The stability and uniqueness suppliers have corrected-path approval (4326).

```mermaid
flowchart LR
  n0["One datum satisfies the original goal"]
  n1["Construct the reference scalar"]
  n2["Verify the two-knot geometry"]
  n3["Supply the minimum on this datum"]
  n4["Prove the adjoint curvature inequality"]
  n5["Control the mass at each knot"]
  n6["Choose constants before the amplitude"]
  n7["Input 1 · bound the static core"]
  n8["hReg · interior regularity"]
  n9["Input 2 from the curvature inequality"]
  n10["Produce the weak solution"]
  n11["Recover a physical Good correction"]
  n12["Input 3 · ordinary boundary calculus"]
  n13["Prove uniqueness in the fixed ball"]
  n1 --> n0
  n2 --> n0
  n3 --> n0
  n6 --> n3
  n4 --> n3
  n5 --> n4
  n7 --> n6
  n9 --> n6
  n10 --> n6
  n11 --> n6
  n12 --> n6
  n13 --> n6
  n8 --> n7
```

## One datum satisfies the original goal

`KWReferenceCurvature.exists_valid_scalar_minimum_kw_target`

Choose the scalar supplied by reference, set datum = withScalar scalar, and give Lean the validity proof, scalar proof and curvature minimum for that very datum. The stored type matches the historical existential.

[Corrected curvature existential](../lean/KWReferenceCurvatureGoal.lean) · [Stored goal type comparison](../proof/evidence/kw-proof-lean--lean-curv-type.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean)

```mermaid
flowchart LR
  n0["Choose one reference scalar"]
  n1["Define the datum with that scalar"]
  n2["Extract its scalar-data proof"]
  n3["Establish geometric validity"]
  n4["Evaluate the curvature minimum at the datum"]
  n5["Introduce the witness with all three properties"]
  n0 --> n1
  n0 --> n2
  n0 --> n3
  n1 --> n4
  n2 --> n5
  n3 --> n5
  n4 --> n5
```

- [Choose one reference scalar](../lean/KWReferenceCurvatureGoal.lean#L9-L10) · lines 9–10
- [Define the datum with that scalar](../lean/KWReferenceCurvatureGoal.lean#L10-L12) · lines 10–12
- [Extract its scalar-data proof](../lean/KWReferenceCurvatureGoal.lean#L12-L14) · lines 12–14
- [Establish geometric validity](../lean/KWReferenceCurvatureGoal.lean#L16-L18) · lines 16–18
- [Evaluate the curvature minimum at the datum](../lean/KWReferenceCurvatureGoal.lean#L16-L18) · lines 16–18
- [Introduce the witness with all three properties](../lean/KWReferenceCurvatureGoal.lean#L16-L18) · lines 16–18

## Construct the reference scalar

`KWExistentialSource.reference`

Solve the Dirichlet problem on boxes, pass to a weak solution on the half-space and recover the classical equation with a signed test. The resulting u on the reference geometry satisfies smoothness, the scalar equation S1, the global logarithmic bound S2 and the compact ordinary-boundary limit S3. Here Classical.choose selects u and scalar_data extracts its ScalarData proof.

[Reference scalar and box solvers](../lean/KWExistentialReference.lean) · [Signed test for the classical scalar equation](../lean/KWPositiveWeakTest.lean) · [Corrected curvature existential](../lean/KWReferenceCurvatureGoal.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean)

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

[Reference datum and geometry proof](../lean/Core212.lean) · [Corrected curvature existential](../lean/KWReferenceCurvatureGoal.lean) · [Explicit two-knot fixture and its validity](../lean/AdmissibleDataFixture.lean)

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

## Supply the minimum on this datum

`KWAdjointCurvature.minimum_target`

Apply minimum_of_acceleration to d with physical_acceleration d as its supplier. The minimum takes ValidData d and ScalarData d as premises. The existential provides proofs of both for its witness.

[Minimum theorem and its assembly](../lean/KWCurvatureMinimum.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean)

## Prove the adjoint curvature inequality

`KWAdjointCurvature.physical_acceleration`

The intervening theorem diagonal uses both knot masses in localized integration by parts. Polarizing that diagonal identity gives symmetry on the physical adjoint graph and hence 0 ≤ ‖y‖² + Re⟨x, Ay⟩ whenever Ax = y.

[Knot masses, polarization and annihilator](../lean/KWPhysicalDefectCurvature.lean) · [Convexity and whole-line vanishing](../lean/KWAdjointCurvature.lean)

```mermaid
flowchart LR
  n0["Control knot 0"]
  n1["Control knot 1"]
  n2["Integrate by parts at the common radius"]
  n3["Test the diagonal at x + y"]
  n4["Test the diagonal at x + i y"]
  n5["Recover the mixed adjoint pairing"]
  n6["Deduce the nonnegative acceleration"]
  n0 --> n2
  n1 --> n2
  n2 --> n3
  n2 --> n4
  n3 --> n5
  n4 --> n5
  n2 --> n5
  n5 --> n6
```

- [Control knot 0](../lean/KWPhysicalDefectCurvature.lean#L25-L26) · lines 25–26
- [Control knot 1](../lean/KWPhysicalDefectCurvature.lean#L25-L26) · lines 25–26
- [Integrate by parts at the common radius](../lean/KWPhysicalDefectCurvature.lean#L27-L31) · lines 27–31
- [Test the diagonal at x + y](../lean/KWPhysicalDefectCurvature.lean#L36-L41) · lines 36–41
- [Test the diagonal at x + i y](../lean/KWPhysicalDefectCurvature.lean#L36-L43) · lines 36–43
- [Recover the mixed adjoint pairing](../lean/KWPhysicalDefectCurvature.lean#L46-L55) · lines 46–55
- [Deduce the nonnegative acceleration](../lean/KWAdjointCurvature.lean#L14-L17) · lines 14–17

## Control the mass at each knot

`KWAdjointCurvature.knot_mass`

For each of the two knot centers, choose a radius before u. The inverse-radius integral is finite for every u in the spatial adjoint domain. The angular graph gap and Hardy bound apply to the polar profiles of u and its actual adjoint image.

[Knot masses, polarization and annihilator](../lean/KWPhysicalDefectCurvature.lean) · [Radial estimate for general adjoint vectors](../lean/KWAdjointKnotMass.lean)

```mermaid
flowchart LR
  n0["Choose the angular graph and its Hardy bound"]
  n1["Use the original angular gap"]
  n2["Construct the localized multiplier family"]
  n3["Put the adjoint vector and image in polar coordinates"]
  n4["Test the closed polar weak equation"]
  n5["Deduce the physical inverse-radius mass"]
  n0 --> n1
  n0 --> n2
  n2 --> n4
  n1 --> n5
  n3 --> n5
  n4 --> n5
```

- [Choose the angular graph and its Hardy bound](../lean/KWPhysicalDefectCurvature.lean#L15-L19) · lines 15–19
- [Use the original angular gap](../lean/KWPhysicalDefectCurvature.lean#L17-L20) · lines 17–20
- [Construct the localized multiplier family](../lean/KWAdjointKnotMass.lean#L49-L56) · lines 49–56
- [Put the adjoint vector and image in polar coordinates](../lean/KWAdjointKnotMass.lean#L57-L61) · lines 57–61
- [Test the closed polar weak equation](../lean/KWAdjointKnotMass.lean#L63-L66) · lines 63–66
- [Deduce the physical inverse-radius mass](../lean/KWAdjointKnotMass.lean#L59-L66) · lines 59–66

## Choose constants before the amplitude

`KWAdjointCurvature.minimum_of_acceleration`

Combine the core bound with the annihilator to obtain the unweighted inverse, transfer it to a small weight, and solve. Choose ε, C, ρ and r with Cρ ≤ r before s. Every |s₀| + |s₁| < ρ gives valid geometry, a Good correction and fixed-radius uniqueness.

[Minimum theorem and its assembly](../lean/KWCurvatureMinimum.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean)

```mermaid
flowchart LR
  n0["Get coercivity and select the weight"]
  n1["Build the inverse at weight zero"]
  n2["Transfer the inverse to the selected weight"]
  n3["Assemble the scalar estimates"]
  n4["Construct the weak solution"]
  n5["Prepare regularity and ordinary trace"]
  n6["Obtain the fixed uniqueness radius"]
  n7["Choose a common amplitude radius"]
  n8["Prove existence and uniqueness for each small bend"]
  n0 --> n1
  n1 --> n2
  n0 --> n2
  n2 --> n4
  n3 --> n4
  n3 --> n5
  n0 --> n5
  n4 --> n7
  n5 --> n7
  n6 --> n7
  n7 --> n8
  n4 --> n8
  n5 --> n8
  n6 --> n8
```

- [Get coercivity and select the weight](../lean/KWCurvatureMinimum.lean#L16-L21) · lines 16–21
- [Build the inverse at weight zero](../lean/KWCurvatureMinimum.lean#L20-L23) · lines 20–23
- [Transfer the inverse to the selected weight](../lean/KWCurvatureMinimum.lean#L21-L25) · lines 21–25
- [Assemble the scalar estimates](../lean/KWCurvatureMinimum.lean#L17-L19) · lines 17–19
- [Construct the weak solution](../lean/KWCurvatureMinimum.lean#L23-L25) · lines 23–25
- [Prepare regularity and ordinary trace](../lean/KWCurvatureMinimum.lean#L26-L31) · lines 26–31
- [Obtain the fixed uniqueness radius](../lean/KWCurvatureMinimum.lean#L32-L35) · lines 32–35
- [Choose a common amplitude radius](../lean/KWCurvatureMinimum.lean#L33-L40) · lines 33–40
- [Prove existence and uniqueness for each small bend](../lean/KWCurvatureMinimum.lean#L40-L43) · lines 40–43

## Input 1 · bound the static core

`Input1Unconditional.core_lower_bound`

Interior regularity gives a smooth representative for a spatial kernel field. Its five projections vanish. The compact-error estimate, zero kernel and symmetry give the unweighted core bound. Lean also supplies the proved charge-two exclusion on [1/2, 3/2] to the kernel theorem. The even-six proof ignores this argument and the odd-six wrapper drops it.

[Input 1 core lower bound](../lean/Input1UnconditionalCoercivity.lean) · [Minimum theorem and its assembly](../lean/KWCurvatureMinimum.lean) · [First-order lower bound consuming hReg](../lean/Input1FirstOrderComplete.lean)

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

## Input 2 from the curvature inequality

`KWAdjointCurvature.annihilator_of_acceleration`

Given the curvature inequality, weak_zero mollifies the weak adjoint equation in time. The squared norm is convex, nonnegative and integrable on the whole line, so it vanishes. Injectivity of the time representation gives the required zero annihilator.

[Knot masses, polarization and annihilator](../lean/KWPhysicalDefectCurvature.lean) · [Convexity and whole-line vanishing](../lean/KWAdjointCurvature.lean)

```mermaid
flowchart LR
  n0["Represent the annihilator as a time field"]
  n1["Smooth in time and identify two derivatives"]
  n2["Place the smoothed pair in the adjoint graph"]
  n3["Use acceleration to get convex squared norm"]
  n4["Use integrability to force the norm to vanish"]
  n5["Return to the original annihilator by injectivity"]
  n0 --> n1
  n0 --> n2
  n1 --> n3
  n2 --> n3
  n3 --> n4
  n0 --> n4
  n4 --> n5
```

- [Represent the annihilator as a time field](../lean/KWPhysicalDefectCurvature.lean#L62-L67) · lines 62–67
- [Smooth in time and identify two derivatives](../lean/KWAdjointCurvature.lean#L58-L64) · lines 58–64
- [Place the smoothed pair in the adjoint graph](../lean/KWAdjointCurvature.lean#L65-L70) · lines 65–70
- [Use acceleration to get convex squared norm](../lean/KWAdjointCurvature.lean#L71-L73) · lines 71–73
- [Use integrability to force the norm to vanish](../lean/KWAdjointCurvature.lean#L72-L78) · lines 72–78
- [Return to the original annihilator by injectivity](../lean/KWPhysicalDefectCurvature.lean#L65-L69) · lines 65–69

## Produce the weak solution

`KWA3WeakExistence.conditional_weak_solution`

The assembly passes the weighted inverse and scalar estimates to this theorem. It returns valid bent geometry and a weak solution X whose energy-space norm is bounded by a constant times the amplitude.

[Weak-solution theorem](../lean/A3WeakExistence.lean) · [Minimum theorem and its assembly](../lean/KWCurvatureMinimum.lean)

```mermaid
flowchart LR
  n0["Build contraction data from the weighted inverse"]
  n1["Choose a uniform forcing and contraction radius"]
  n2["Obtain valid small-bend geometry"]
  n3["Solve the nonlinear graph equation"]
  n4["Interpret the graph solution as a weak solution"]
  n5["Package geometry, solution and linear norm bound"]
  n0 --> n1
  n2 --> n1
  n0 --> n3
  n1 --> n3
  n3 --> n4
  n2 --> n5
  n4 --> n5
  n3 --> n5
```

- [Build contraction data from the weighted inverse](../lean/A3WeakExistence.lean#L21-L23) · lines 21–23
- [Choose a uniform forcing and contraction radius](../lean/A3WeakExistence.lean#L25-L38) · lines 25–38
- [Obtain valid small-bend geometry](../lean/A3WeakExistence.lean#L23-L24) · lines 23–24
- [Solve the nonlinear graph equation](../lean/A3WeakExistence.lean#L47-L51) · lines 47–51
- [Interpret the graph solution as a weak solution](../lean/A3WeakExistence.lean#L49-L53) · lines 49–53
- [Package geometry, solution and linear norm bound](../lean/A3WeakExistence.lean#L49-L53) · lines 49–53

## Recover a physical Good correction

`KWA3BranchGood.branch_good_from_named_inputs`

The assembly passes this theorem Input 3, ordinary_calculus at the selected weight, together with interior smoothing and scalar estimates. Applied to X, it gives the smooth correction, gauge and KW equations, energy bound, and all five boundary conclusions O1, O2, K1, H1 and E1.

[Weak branch to Good correction](../lean/A3BranchGood.lean) · [Ordinary calculus for every weight](../lean/Input3OrdinaryCalculusComplete.lean) · [Minimum theorem and its assembly](../lean/KWCurvatureMinimum.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean)

```mermaid
flowchart LR
  n0["Build compact interior Hölder estimates"]
  n1["Supply interior smoothing at small amplitude"]
  n2["Choose the smooth physical representative"]
  n3["Bound its unweighted energy"]
  n4["Show its augmented source vanishes"]
  n5["Restrict its Hölder bound to ordinary patches"]
  n6["Apply ordinary calculus to recover the trace"]
  n7["Verify Good on the same representative"]
  n0 --> n2
  n1 --> n2
  n2 --> n3
  n2 --> n4
  n2 --> n5
  n3 --> n6
  n4 --> n6
  n5 --> n6
  n6 --> n7
  n2 --> n7
```

- [Build compact interior Hölder estimates](../lean/A3BranchGood.lean#L33-L37) · lines 33–37
- [Supply interior smoothing at small amplitude](../lean/A3BranchGood.lean#L38-L45) · lines 38–45
- [Choose the smooth physical representative](../lean/A3BranchGood.lean#L44-L45) · lines 44–45
- [Bound its unweighted energy](../lean/A3BranchGood.lean#L46-L51) · lines 46–51
- [Show its augmented source vanishes](../lean/A3BranchGood.lean#L52-L54) · lines 52–54
- [Restrict its Hölder bound to ordinary patches](../lean/A3BranchGood.lean#L55-L60) · lines 55–60
- [Apply ordinary calculus to recover the trace](../lean/A3BranchGood.lean#L55-L61) · lines 55–61
- [Verify Good on the same representative](../lean/A3BranchGood.lean#L61-L63) · lines 61–63

## Input 3 · ordinary boundary calculus

`Input3OrdinaryCalculusComplete.ordinary_calculus`

Separated-source local estimates give the ordinary boundary bounds when 0 < ν < 1/4. OrdinaryCalculus has these bounds on ν as premises. The minimum assembly supplies them at its selected weight and passes the estimates to branch_good_from_named_inputs.

[Ordinary calculus for every weight](../lean/Input3OrdinaryCalculusComplete.lean) · [Minimum theorem and its assembly](../lean/KWCurvatureMinimum.lean) · [Weak branch to Good correction](../lean/A3BranchGood.lean) · [Curvature proof-walk checks](../proof/evidence/kw-proof-lean--lean-curv-walk.lean) · [Separated-source estimates for both local rows](../lean/Input3SeparatedLocalRows.lean) · [From the local rows to ordinary calculus](../lean/Input3MaskedStationTransfer.lean)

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

## Prove uniqueness in the fixed ball

`KWNonlinearStability.unique_of_stability`

The physical stability theorem gives agreement when two small smooth corrections have equal augmented source. The equations and gauge condition make each competitor’s source zero. The corrections therefore agree on the half-space.

[Fixed-radius uniqueness from stability](../lean/KWResidualMinimum.lean) · [Physical residual stability theorem](../lean/KWPhysicalResidualStability.lean) · [Minimum target and competitor definitions](../lean/MinimumTarget.lean)

```mermaid
flowchart LR
  n0["Obtain physical stability on a fixed ball"]
  n1["Use gauge and KW for the first competitor"]
  n2["Use gauge and KW for the second competitor"]
  n3["Identify the two augmented sources"]
  n4["Apply stability to get equality on the half-space"]
  n1 --> n3
  n2 --> n3
  n0 --> n4
  n3 --> n4
```

- [Obtain physical stability on a fixed ball](../lean/KWResidualMinimum.lean#L10-L15) · lines 10–15
- [Use gauge and KW for the first competitor](../lean/KWResidualMinimum.lean#L16-L18) · lines 16–18
- [Use gauge and KW for the second competitor](../lean/KWResidualMinimum.lean#L19-L20) · lines 19–20
- [Identify the two augmented sources](../lean/KWResidualMinimum.lean#L16-L20) · lines 16–20
- [Apply stability to get equality on the half-space](../lean/KWResidualMinimum.lean#L13-L20) · lines 13–20

## Proof-walk exclusions

`Input2Unconditional.domain`

The corrected endpoint walk excludes this spatial domain supplier. The curvature proof derives the needed adjoint pairing from estimates at the two knots.

`Input2Unconditional.static_zero_annihilator`

The hDOM-based zero-annihilator theorem is explicitly excluded. The curvature assembly uses annihilator_of_acceleration.

`Input2KnotRecovery.mass_from_angular`

The walk excludes this theorem for positive deficiency vectors. KWAdjointCurvature.mass_from_angular supplies inverse-radius control for every adjoint vector.

`KWThreeInputsUnconditional.minimum_target`

The walk excludes the three-input minimum used by the direct route. The curvature endpoint invokes KWAdjointCurvature.minimum_target.
