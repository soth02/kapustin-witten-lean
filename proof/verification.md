# Reading the verification record

## Release checks on November 22, 2026

| Check | Result |
| --- | --- |
| Lean source import headers | The Lean header parser matched the ordered direct imports for all 5,225 project files to their selected objects. |
| Geometry seed | The 17 project dependencies and `KWSeed` compiled from source with the upstream object cache. The default `lake build` also passed in a private checkout with the pinned upstream packages. |
| Both minimum theorems | The exported endpoint sources compiled at trust level zero against the unpacked snapshot in a fresh output directory. Lean accepted the same-datum existential for both and reported `propext`, `Classical.choice` and `Quot.sound` for each. |
| Replay assets | All 35 parts unpacked and all 7,845 non-toolchain object hashes matched. |

These checks ran on Windows with Lean 4.19.0 against the module inventory whose SHA-256 is `4c4f6198fdfe88eed77d64e069766434f56f016c3b9c34340aa5999642b347ed`. To repeat the header comparison, run `python tools/kw.py headers`. The compile commands are in the project README.

## Source and review evidence

The two endpoint import graphs contain 9,106 and 9,116 modules respectively. Shared module names have the same object hash and import list. Their union contains 9,117 modules.

Of the 5,225 project sources in the November 22 snapshot, 5,222 matched a recorded producer source hash for the selected object. Two matched a source recorded alongside a selected Lake build trace. For `SU2Coordinates`, a trust-zero recompilation reproduced the selected object byte for byte. The [source gap list](source-gaps.json) is empty for this snapshot.

The [module index](modules.json) gives each project file’s distributed source hash (`source.sha256`), evidence class and selected object hash. Two [mathlib adaptations](../notices/README.md) carry an updated license and modification notice in their opening comment. For those two files, `source.snapshot_sha256` records the producer source hash. The package verifier restores the original license line in memory and checks that hash as well. The inventory digest in the November 22 record above identifies the inventory before these notices were added.

The optional replay cache preserves one selected object per module outside the Lean toolchain. The unpacker checks every archive and every object. The seed command builds the geometry fixture and its project imports in an empty object directory using only upstream dependencies. The endpoint command recompiles the two endpoint sources, checks their type against the shared existential and reads the transitive axioms from Lean. The [review snapshot](reviews.json) also includes the original proof-walk summaries and receipt digests.

## What is admitted in the historical sources?

Both import graphs include four files containing direct `sorry` proof bodies. Importing a module makes its declarations available. Lean's `#print axioms` follows the constants used by a particular declaration.

| Imported module | Direct admitted proof bodies |
| --- | ---: |
| [CPhysZeroEncodedBlock0Matching180](../lean/CPhysZeroEncodedBlock0Matching180.lean) | 16 |
| [CPhysZeroEncodedBlock7Matching180](../lean/CPhysZeroEncodedBlock7Matching180.lean) | 1 |
| [KerRealSeamBPortContract1183](../lean/KerRealSeamBPortContract1183.lean) | 11 |
| [MWLitSpModeContract784](../lean/MWLitSpModeContract784.lean) | 26 |

The total is 54. The endpoint command audits both existential endpoints, the residual companion, the named minimum, both bend corollaries and the worked example. The three allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A downstream theorem can use different declarations from the same modules, so its own `#print axioms` report matters.

## Reproduce the checks in v0.1.1

The historical [module inventory](modules.json) has SHA-256 `598dc2c802d853f65b4dab9a05b7a8041cb7858abf3131d1c62f3a37c3a8afa8`. The reference corollaries and example are release sources layered on that inventory. The [endpoint driver](../checks/Endpoints.lean) re-elaborates against the frozen objects and audits the declarations. The [kernel driver](../checks/KernelReplay.lean) rechecks stored proof terms starting from the two historical existential endpoints and the residual-error companion. The release commands use the matching Windows toolchain and hash-pinned dependencies. A different platform or Lean version needs its own verification.

The earlier [review decisions](reviews.json) concern the original theorem submissions and their suppliers. For the mathematical scope of an application, read the definitions of `ValidData`, `ScalarData` and `MinimumKWTarget` for the datum in question.

### Reference results and controls

The same three axioms occurred for each of the seven advertised declarations. The 32 entries in the interface index resolved under Lean 4.19.0. Two altered copies of the reference theorem failed to compile at the corresponding proof steps. The first supplied $a<\rho$ where $|a|<\rho$ was needed. The second asserted a displacement of $a+1$ where the curve definition and unit profile give $a$.

Two controls exercised the stored-proof checker itself. Giving the real dependency `Eq.symm` the proof term `True.intro` made the kernel reject its type. Giving `Classical.choice` the type `True` while retaining its permitted name failed the signature comparison against the pinned toolchain. The checker also tests a valid and a deliberately mistyped proof of the curvature datum's scalar hypotheses as part of a successful run.

The kernel command reports progress every 10,000 declarations submitted to the kernel. Some intervals can take over an hour on the reference machine. A completed run prints the three roots, the result of the control, and `KERNEL_REPLAY_OK`. The CLI checks the marker and process exit status.

### Frozen proof replay on November 24, 2026

The command exited successfully after checking the two historical minimum theorems and the residual companion. It verified the hashes of 5,225 project, 2,620 upstream and 1,272 toolchain objects, then submitted declarations to the Lean 4.19.0 kernel in a fresh environment at trust level zero. Constructor families and quotient primitives can introduce several names in one submission.

| Root added to the replay | Cumulative distinct names reached |
| --- | ---: |
| `KWExistentialSource.exists_valid_scalar_minimum_kw_target` | 174,938 |
| `KWReferenceCurvature.exists_valid_scalar_minimum_kw_target` | 174,972 |
| `KWReferenceCurvature.reference_with_error` | 174,977 |

The kernel accepted **173,713 submissions** in 2 h 46 min. The reached axioms were `propext`, `Classical.choice` and `Quot.sound`. The valid scalar proof passed and its mistyped replacement failed. This replay uses the official Lean kernel and follows the declaration dependencies of these three roots. The source rebuild checks a different property. It asks whether the distributed Lean text elaborates using only freshly compiled project dependencies.

### Full project source rebuild on Windows

All **5,225 historical project modules** elaborated from the distributed Lean sources with the pinned Windows Lean 4.19.0 toolchain. The build began with an empty project-object directory. It checked source and import hashes, built modules in dependency order at trust level zero and imported only fresh project objects, the 2,620 pinned upstream objects and the pinned toolchain. Resumed stages reverified the hashes of every inherited project source and object. Both terminal proofs checked against the shared existential on this build.

Of the 5,225 rebuilt objects, 1,646 exactly reproduced the archived SHA-256. A declaration-by-declaration comparison covered all 3,579 differing objects. After pairing 2,094 generated private names and nine path-sensitive instance or auxiliary names, all 217,652 declaration types and all 24 recursor rule bodies agreed up to renaming of bound variables. All definition bodies in the comparison agreed. Of 217,574 stored bodies, 97 theorem proofs differed structurally. Historical-path controls accounted for the 54 labeled admissions. The other 43 were different proof terms at matching theorem types. The comparison also checked import lists and extension entry counts. Those counts do not certify the contents of every extension entry.

The build produced the 54 expected admission warnings in the four modules listed above. The named reference results and the worked example also compiled using the fresh project objects. All seven public declarations had the same three transitive axioms on both builds. [Machine-readable verification record](validation.json)

## Fixed profiles and the finite-boundary comparison (December 1, 2026)

The extension to the November 30 snapshot quantifies over the two profiles before the four constants and both amplitudes. Lean 4.19.0 elaborated the new source at trust level zero against the reference objects. The downstream audit of `KWFixedProfiles.minimum` returned `propext`, `Classical.choice` and `Quot.sound`. Replacing the physical displacement of strand `j` with the profile of `j.rev` in a scratch copy failed at the definitional curve identity. The endpoint command includes the new source and audit. [Source](../lean/KWFixedProfiles.lean) · [Axiom check](../checks/FixedProfiles.lean)

The local generalized Nahm pole discussion compares the checked fields and bounds with the hypotheses of Mazzeo–Witten, Theorem 9.6 and the ordinary-boundary Proposition 5.9. The symbolic checker independently verifies the local scalar residual, the other root's connection phase and the change of matrix basis. Its scope is those identities. An all-order conclusion for the bent solution would require localization along the noncompact strands, compatibility of the gauge and approximate background, and the initial weighted regularity in the ordinary-boundary theorem. [Comparison](../paper/boundary-comparison.tex) · [Symbolic checks](../paper/check_direct_algebra.py)

### Lean proofs for the finite-boundary estimates

Three straight-model results use the polynomial of the released datum, including its nonvanishing other-root factor. Lean checks the local KW equations, the background gauge row for the actual field difference, and the Euclidean estimate $|F_0-F_m|\le C y/R$ in the entire positive half-ball. The scalar calculation proves $0\le u-u_m\le y^2/R$ for $R<1$ and controls its unscaled gradient for $R<1/4$. A separate theorem proves that two height-scaled transverse Higgs components approach an explicit smooth trace, with error at most $CR$, even when the direction approaches the equator. [Model and scalar](../lean/KWBoundaryModel.lean) · [Gauge](../lean/KWBoundaryGauge.lean) · [Field estimate](../lean/KWBoundaryField.lean) · [Corner trace](../lean/KWBoundaryCorner.lean)

For fixed profiles, the smooth representative in `KWBoundaryComparison.fixed_profiles` satisfies the minimum, its compact-window height estimate and the full-hemisphere estimate against the bent approximation. The consumer takes half the amplitude threshold to exhibit a physically displaced strand. The two check files audit eleven declarations. Each returned only `propext`, `Classical.choice` and `Quot.sound` at Lean trust level zero against the pinned reference dependencies. In scratch copies Lean rejected increasing the scalar barrier by an additive one, strengthening the bent radial exponent by one, and reversing the sign of the imaginary-part product in the model’s real coefficient. [Bent theorem](../lean/KWBoundaryComparison.lean) · [Boundary audit](../checks/BoundaryComparison.lean) · [Trace audit](../checks/BoundaryCorner.lean)

The paper discusses the published knot and ordinary-boundary regularity results for compatible higher-order expansions. The Lean trace theorem above identifies the leading value of the two specified components of the straight solution. [Boundary discussion](../paper/boundary-comparison.tex)

### Bent fields, all 24 coefficients and the explicit comparison

In the physical orthonormal Fermi frame the difference between the bent approximation and the straight background is exactly a connection term. Lean extends this unscaled term smoothly across the front face and its equator. At fixed strand parameter a single convergent power series in the normal radius and direction sums to the actual difference throughout the physical part of a neighborhood. The normalized, phase-corrected charge-one model has an analytic extension there as well, including the connection contribution from the other root. [Frame extension and series](../lean/KWBentCorner.lean) · [Exact weighted model and comparison](../lean/KWChargeOneCorner.lean)

For the solution with arbitrary fixed smooth compactly supported profiles, `KWFiniteBoundary.fixed_profiles` retains the minimum and uniqueness radius. Lean proves that the height-scaled field approaches one explicit signed polynomial for all 24 coefficients on either strand. The error against the height-scaled explicit comparison is at most $A(Rb)^\nu+B Rb^2$ in Euclidean norm, where $b=y/R$. The constants are local to the strand interval and the chosen solution, uniformly in the angle. The straight scalar estimate supplies the second term. The nonlinear correction supplies the first. Gauge fixing for the solution is relative to the released bent approximation. The paper discusses the regularity theory for higher coefficients. [Full trace](../lean/KWBentTrace.lean) · [Euclidean estimate](../lean/KWFiniteBoundary.lean)

The new check file audits 21 declarations, including a consumer at half the amplitude threshold where the first strand moves. It runs with the release endpoint checks. Scratch mutations on the pinned imports dropped the height-square from the opposite-root distance, reversed the other-root connection derivative, and raised the nonlinear exponent by one. Lean rejected them at the physical distance identity, the scalar gradient identity and the final error estimate, respectively. [Consumer and axiom audits](../checks/FiniteBoundary.lean)

### Gauge relative to the physical comparison field

Write $F=B+v$ for the solution in its constructed gauge, with bent approximation $B$ and nonlinear correction $v$. Let $M$ denote the explicit comparison on the physical inner collar and set $E=B-M$. Lean identifies the entire height-scaled Fermi read of $M$ with the analytic comparison above. It also proves that the physical Euclidean norm of $E$ is exactly the norm of the straight background discrepancy. [Physical identification and norm identity](../lean/KWComparisonGauge.lean)

For either strand, any strand parameter, and the open hemisphere, the relative gauge operator satisfies $G_M(F-M)=G_M(E)-Q(E,v)$, where $Q$ sums the connection and Higgs Lie brackets over the four coordinate directions. The proof differentiates in physical coordinates using the inverse Fermi collar. On $0<R<\min(1/4,r_1,Y)$, the maximum absolute gauge component of $Q$ is at most $L(y/R)\lVert v\rVert_2$, with $v$ in the physical Euclidean field norm. The background term $G_M(E)$ is still present. [Gauge identity and estimate](../lean/KWComparisonGauge.lean) · [Physically displaced example and axiom audits](../checks/ComparisonGauge.lean)

Reversing the bracket sign in a scratch copy made Lean reject the full-field identity at the sign of the commutator. The release consumer checks this identity, the size estimate and a solution on which the first strand moves. [Axiom checks](../checks/ComparisonGauge.lean)

### Quadratic scalar decay at the ordinary boundary

Let $D$ be the planar distance to the nearer of the two roots and $e=u-\log(y|P|)$ for the straight scalar used in the construction. The scalar barriers imply $0\leq e\leq (4/3)(y/D)^2$ at all positive heights when $D>0$. For $0<y\leq D$ they also imply $e\geq (1/4)(y/D)^2$. In the rescaled scalar equation the forcing coefficient has a uniform Lipschitz bound. Applying the proved interior scalar estimate gives a single collar and constant controlling the first and second derivatives at exponent two. On any compact ordinary patch this gives $|e|\leq C y^2$, $|\partial_i e|\leq C y$ and $|\partial_i\partial_j e|\leq C$. [Ordinary barriers and derivative bounds](../lean/KWOrdinaryRates.lean)

The midpoint of the reference strands has $D=4$. The release consumer checks both numerical bounds there and rules out every cubic upper bound on a punctured interval, including bounds with freely chosen constants. The release audit checks four supplier theorems and these two concrete consequences. The estimates concern the scalar in the straight background. The paper discusses higher-order regularity of the nonlinear bent solution separately. [Concrete midpoint check](../checks/OrdinaryRates.lean)
