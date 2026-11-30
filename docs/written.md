# Written proof with analytic assumptions

The written scalar and operator arguments supply the hypotheses of a checked composition at one datum, subject to the source and domain conditions at each step.

This route reaches the original existential conditionally. The four scalar PDE imports and three analytic inputs are explicit in the final Lean implication. The manuscript’s two-bend theorem separately assumes the charge-one and charge-two spectral input I1 and the ordinary-boundary parametrix I3.

**Conditional written proof.** The written suppliers retain their analytic assumptions. Review 4300 cleared one provenance issue in the checked seven-input implication. Its conclusion still requires the four scalar inputs, core lower bound, zero annihilator and ordinary calculus.

```mermaid
flowchart LR
  n0["Construct one valid scalar datum"]
  n1["Bound energy by the linearized output"]
  n2["Prove the range has zero annihilator"]
  n3["Recover ordinary boundary regularity"]
  n4["Apply all three inputs at the constructed datum"]
  n0 --> n4
  n1 --> n4
  n2 --> n4
  n3 --> n4
```

## Construct one valid scalar datum

`KWJoint681.scalarData_of_four_smooth`

Sattinger’s barrier theorem and three Gilbarg–Trudinger estimates supply the four smooth PDE premises. Their composition yields one d carrying both ValidData d and ScalarData d. The guards refer to the same scalar.

[Four-premise construction of a valid scalar datum](../proof/evidence/kw-proof-written--w-datum-proof.lean)

```mermaid
flowchart LR
  n0["Assume the smooth Sattinger barrier result"]
  n1["Assume the interior L⁴ estimate for second derivatives"]
  n2["Assume the Sobolev embedding"]
  n3["Assume the interior Schauder estimate"]
  n4["Derive the two further regularity clauses"]
  n5["Construct one valid datum carrying the scalar"]
  n3 --> n4
  n0 --> n5
  n1 --> n5
  n2 --> n5
  n3 --> n5
  n4 --> n5
```

- [Assume the smooth Sattinger barrier result](../proof/excerpts/kw-proof-written--w-sattinger-17-23.txt) · lines 17–23
- [Assume the interior L⁴ estimate for second derivatives](../proof/excerpts/kw-proof-written--w-gt-19-21.txt) · lines 19–21
- [Assume the Sobolev embedding](../proof/excerpts/kw-proof-written--w-gt-22-24.txt) · lines 22–24
- [Assume the interior Schauder estimate](../proof/excerpts/kw-proof-written--w-gt-25-26.txt) · lines 25–26
- [Derive the two further regularity clauses](../proof/evidence/kw-proof-written--w-datum-proof.lean#L18-L20) · lines 18–20
- [Construct one valid datum carrying the scalar](../proof/evidence/kw-proof-written--w-datum-proof.lean#L13-L20) · lines 13–20

## Bound energy by the linearized output

`∃ C₀ > 0, CoreLowerBound d hs.1 0 C₀`

At each valid scalar datum, the compact-error estimate and vanishing of the transverse kernel yield a positive lower bound on the four-dimensional core. The written estimates use the transported charge-two Mazzeo–Witten model estimate. This earlier kernel argument uses the corrected charge-two Taubes interval [1/2, 3/2] to obtain square integrability at infinity. The direct manuscript instead proves spatial kernel vanishing by sector identities and weighted half-space estimates.

```mermaid
flowchart LR
  n0["Identify the transverse operator on time slices"]
  n1["Cancel the integrated time cross term"]
  n2["Invoke vanishing of the spatial kernel"]
  n3["Obtain the coercive estimate on each slice"]
  n4["Integrate in time and take square roots"]
  n0 --> n1
  n2 --> n3
  n0 --> n3
  n1 --> n4
  n3 --> n4
```

- [Identify the transverse operator on time slices](../proof/excerpts/kw-proof-written--w-coercive-proof-59-66.txt) · lines 59–66
- [Cancel the integrated time cross term](../proof/excerpts/kw-proof-written--w-coercive-proof-75-85.txt) · lines 75–85
- [Invoke vanishing of the spatial kernel](../proof/excerpts/kw-proof-written--w-coercive-proof-87-90.txt) · lines 87–90
- [Obtain the coercive estimate on each slice](../proof/excerpts/kw-proof-written--w-coercive-proof-89-91.txt) · lines 89–91
- [Integrate in time and take square roots](../proof/excerpts/kw-proof-written--w-coercive-proof-91-97.txt) · lines 91–97

## Prove the range has zero annihilator

`StaticZeroAnnihilator d hs.1`

Two inverse-radius integrability bounds at the physical knots give the adjoint pairing and force every annihilator to vanish. The written Q-free proof keeps the angular self-adjoint domain, compact resolvent, eigenbasis, original-background remainder estimates and other supplier clauses enumerated in §4 for each guarded datum.

```mermaid
flowchart LR
  n0["Assume the retained angular and physical inputs"]
  n1["Apply the radial estimates on the graph"]
  n2["Transfer both knot masses to physical space"]
  n3["Derive the diagonal adjoint identity"]
  n4["Polarize on the complex adjoint domain"]
  n5["Apply the adjoint-symmetry annihilator result"]
  n0 --> n1
  n1 --> n2
  n2 --> n3
  n3 --> n4
  n4 --> n5
```

- [Assume the retained angular and physical inputs](../proof/excerpts/kw-proof-written--w-ann-proof-118-134.txt) · lines 118–134
- [Apply the radial estimates on the graph](../proof/excerpts/kw-proof-written--w-ann-proof-58-72.txt) · lines 58–72
- [Transfer both knot masses to physical space](../proof/excerpts/kw-proof-written--w-ann-proof-74-81.txt) · lines 74–81
- [Derive the diagonal adjoint identity](../proof/excerpts/kw-proof-written--w-ann-proof-85-88.txt) · lines 85–88
- [Polarize on the complex adjoint domain](../proof/excerpts/kw-proof-written--w-ann-proof-90-94.txt) · lines 90–94
- [Apply the adjoint-symmetry annihilator result](../proof/excerpts/kw-proof-written--w-ann-proof-90-95.txt) · lines 90–95

## Recover ordinary boundary regularity

`∀ ν : ℝ, OrdinaryCalculus ν`

For 0 < ν < 1/4 the Fourier proof uses one solution map across all cutoffs, sources and weights. Its four clauses give ordinary calculus through the zero-profile implication. The proof retains interior elliptic regularity hIR4, the classical estimates CL364 and CL367, and their stated calculus and measure assumptions.

[The fixed-map implication to ordinary calculus](../lean/ZeroJoin353.lean)

```mermaid
flowchart LR
  n0["Fix the Fourier solution map for the weight"]
  n1["Verify the first estimate for that map"]
  n2["Verify the second estimate for that same map"]
  n3["Check the cutoff regularity hypothesis"]
  n4["Obtain all four clauses for one solution map"]
  n5["Apply the zero-profile implication to ordinary calculus"]
  n0 --> n1
  n0 --> n2
  n1 --> n4
  n2 --> n4
  n3 --> n4
  n4 --> n5
```

- [Fix the Fourier solution map for the weight](../proof/excerpts/kw-proof-written--w-ord-proof-98-107.txt) · lines 98–107
- [Verify the first estimate for that map](../proof/excerpts/kw-proof-written--w-ord-proof-108-116.txt) · lines 108–116
- [Verify the second estimate for that same map](../proof/excerpts/kw-proof-written--w-ord-proof-117-126.txt) · lines 117–126
- [Check the cutoff regularity hypothesis](../proof/excerpts/kw-proof-written--w-ord-proof-69-77.txt) · lines 69–77
- [Obtain all four clauses for one solution map](../proof/excerpts/kw-proof-written--w-ord-proof-174-181.txt) · lines 174–181
- [Apply the zero-profile implication to ordinary calculus](../proof/excerpts/kw-proof-written--w-ord-proof-184-191.txt) · lines 184–191

## Apply all three inputs at the constructed datum

`MinimumKWActualDatum947.exists_guarded_minimum_kw_target`

Use the scalar witness and apply the three-input minimum theorem at that very d. For every sufficiently small pair of bends there is a good solution, unique among smooth fixed-gauge competitors in the chosen unweighted energy ball. All four constants precede the amplitudes.

[Seven-input composition at one and the same datum](../proof/evidence/kw-proof-written--w-composition.lean) · [Original definitions of the minimum and its uniqueness class](../lean/MinimumTarget.lean)

```mermaid
flowchart LR
  n0["Assume the four scalar PDE inputs"]
  n1["Choose a valid datum carrying the scalar"]
  n2["Specialize the assumed core estimate to that datum"]
  n3["Specialize the assumed annihilator to that datum"]
  n4["Supply the all-weight ordinary calculus premise"]
  n5["Apply the conditional minimum at the same datum"]
  n0 --> n1
  n1 --> n2
  n1 --> n3
  n1 --> n5
  n2 --> n5
  n3 --> n5
  n4 --> n5
```

- [Assume the four scalar PDE inputs](../proof/evidence/kw-proof-written--w-composition.lean#L15-L19) · lines 15–19
- [Choose a valid datum carrying the scalar](../proof/evidence/kw-proof-written--w-composition.lean#L25-L26) · lines 25–26
- [Specialize the assumed core estimate to that datum](../proof/evidence/kw-proof-written--w-composition.lean#L26-L29) · lines 26–29
- [Specialize the assumed annihilator to that datum](../proof/evidence/kw-proof-written--w-composition.lean#L26-L29) · lines 26–29
- [Supply the all-weight ordinary calculus premise](../proof/evidence/kw-proof-written--w-composition.lean#L22-L24) · lines 22–24
- [Apply the conditional minimum at the same datum](../proof/evidence/kw-proof-written--w-composition.lean#L25-L29) · lines 25–29
