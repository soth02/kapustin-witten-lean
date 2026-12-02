# Small bends of two boundary strands in the Kapustin–Witten equations

KW knot scaffold is a Lean 4 and mathlib project by **Claude + Astra + Soth02**. It studies the Kapustin–Witten equations on Euclidean half-space with two charge-one boundary strands.

**Two straight strands lie on the boundary of a four-dimensional half-space. Give each strand a small, localized bend. The Kapustin–Witten fields can be corrected to fit the new boundary and still solve the equations.** For this reference geometry the proof gives a bound on the correction. Any two smooth solutions in the specified gauge and energy ball agree throughout the open half-space.

[Theorem page and animation](https://soth02.github.io/kapustin-witten-lean/) · [Read Theorem 1 on page 5](paper/kw-two-strands.pdf#page=5) · [Inspect the Lean proof](lean/KWTwoStrandReference.lean) · [Try the worked example](examples/OneStrandBend.lean)

The direct-route manuscript derives the scalar barriers, the five spatial kernel sectors, the charge-one angular mode exclusion, the ordinary trace estimate and the unweighted uniqueness bound. Its final section identifies the physical component calculations supplied by the companion Lean sources. To reproduce the symbolic identities, run `python paper/check_direct_algebra.py` in a Python environment with SymPy installed. [Direct proof (PDF)](paper/two-strand-direct-proof.pdf) · [Symbolic identities](paper/check_direct_algebra.py)

[Apply the theorem to a bend](docs/reuse.md) · [Searchable Lean interfaces](proof/interfaces.json) · [Theorem index for agents](llms.txt) · [Cite the software](CITATION.cff)

[![Boundary illustration. The teal strand bends locally at x = +4 while the orange strand at x = −4 stays straight.](docs/figures/one-strand-bend.png)](https://soth02.github.io/kapustin-witten-lean/#example)

At half the allowed threshold the first strand passes through $(0,4,\rho_0/2)$ at $t=0$. The second stays on $(t,-4,0)$ for every $t$. [Animation (MP4)](docs/figures/one-strand-bend.mp4) · [Illustrated introduction](docs/guide.md)

## Which boundary estimates does Lean prove?

Near either strand let $R$ be the normal radius and $b=y/R$ the height on its unit hemisphere. For the straight solution, Lean proves that the explicit local model solves the KW equations, that the difference is in background gauge, and that its Euclidean norm is at most $C b$. For the bent solution it proves $|F-F^{\rm app}|\le C R^{\nu-1}b^{\nu-1}$ on each compact strand interval, including simultaneous limits $R,b\to0$. The closing discussion compares these estimates with the hypotheses of the published Mazzeo–Witten regularity theorems for all-order expansions. [Straight comparison](lean/KWBoundaryField.lean) · [Bent estimate](lean/KWBoundaryComparison.lean) · [Boundary discussion](paper/boundary-comparison.tex)

In the physical Fermi frame, Lean identifies the boundary limits of all 24 height-scaled components of the **bent solution**. They converge uniformly on compact strand intervals over the open hemisphere, including along sequences with $R\to0$ whose directions tend to the equator. The polynomial giving those values retains the sign of each root. [Bent trace](lean/KWBentTrace.lean)

There is also an explicit comparison field built from the charge-one model, the phase of the other root and the rotation of the frame. After multiplication by height it is smooth through the corner and real analytic in radius and direction at fixed strand parameter. The Euclidean error between this comparison and the height-scaled solution is at most $A(Rb)^\nu+B Rb^2$. This identifies the trace while leaving the higher coefficients of the nonlinear solution undetermined. [Comparison field](lean/KWChargeOneCorner.lean) · [Error estimate](lean/KWFiniteBoundary.lean) · [Verification record](proof/verification.md)

The nonlinear solution satisfies a gauge condition relative to the constructed approximation. Lean also computes what happens when the explicit comparison field is used as the reference. Writing $F=B+v$ for the solution, $M$ for the explicit comparison and $E=B-M$, the gauge equation reads $G_M(F-M)=G_M(E)-Q(E,v)$. Lean bounds the bracket $Q(E,v)$ uniformly up to grazing angles. The background term $G_M(E)$ remains. [Gauge equation for the full field difference](lean/KWComparisonGauge.lean)

Away from the strands, write $e=u-\log(y|P|)$ for the error in the straight reference scalar. On each compact ordinary patch, Lean proves $e=O(y^2)$, $\nabla e=O(y)$ and a bounded Hessian. At the midpoint between the strands, $y^2/64\leq e\leq y^2/12$ for $0<y\leq4$, so no cubic upper bound holds there. [Ordinary estimates](lean/KWOrdinaryRates.lean) · [Midpoint example](checks/OrdinaryRates.lean)

## Run one check

From the repository root, run the charge-two polynomial certificate with standard Python 3.11 or later.

```sh
python paper/check_charge_two.py
```

The five output rows cover eight polynomial blocks apiece. Their counts of positive-semidefinite coefficient matrices are 2,208, 3,136, 544, 136 and 136, totaling **6,160 exact matrix checks across 40 blocks**. This verifies the positivity calculation used in the charge-two estimate. The original seven declarations and the arbitrary-profile minimum have separate Lean axiom checks. [Python checker](paper/check_charge_two.py) · [Lean verification record](proof/verification.md)

## What is proved?

The straight strands sit at transverse positions +4 and −4. Choose any two smooth, compactly supported bend profiles independently. The scalar, centers and cutoffs are the same for every choice. The theorem fixes its constants **after the profiles and before the amplitudes**. Every sufficiently small amplitude pair admits a smooth correction whose aligned energy plus weighted energy is at most a constant times the sum of the absolute amplitudes. The corrected fields satisfy the gauge condition, the full equations, and the specified limits at the ordinary boundary, at the strands, around loops, and at infinity. [Arbitrary-profile Lean theorem](lean/KWFixedProfiles.lean)

Uniqueness compares smooth exact corrections in the same gauge inside a fixed **unweighted** energy ball. The constructed correction lies in that ball. The term *minimum target* names this list of required conclusions. The result concerns the chosen two-strand family. Other knot configurations require their own data and estimates.

For straight strands, He and Mazzeo prove existence for the dimensionally reduced extended Bogomolny equations for any positive divisor, including the two simple roots here. This project treats longitudinally varying positions with the four-dimensional Euclidean metric fixed. Its inverse controls the gradient and the inverse-height norm over the entire half-space. The closing discussion relates the verified leading fields on ordinary boundary patches and at either strand to the generalized Nahm pole problem studied by Mazzeo and Witten. The Lean minimum directly certifies its five specified limits, including the separate condition at infinity. [He–Mazzeo, Theorem 1.2](https://msp.org/gt/2019/23-5/gt-v23-n5-p06-p.pdf#page=4) · [Boundary discussion](paper/boundary-comparison.tex)

## Read the statement

For the named reference datum, `KWTwoStrandReference.reference_minimum` states that the centers are +4 and −4, both bend profiles equal one at parameter zero, and this same datum satisfies the scalar hypotheses and the minimum. In the slice with amplitudes $(a,0)$, the first strand moves by $a$ at parameter zero and the second strand stays straight. Taking $a=\rho/2$ with the positive threshold supplied by the theorem exhibits a genuinely bent solution. [Reference theorem and both corollaries](lean/KWTwoStrandReference.lean)

The two historical endpoints expose their common conclusion in existential form.

```lean
∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d
```

The direct proof supplies the reference geometry with its constructed scalar as the witness `d`. The named reference theorem uses the curvature proof and exposes the centers and profile values in its statement. The direct theorem also applies to that datum as `KWThreeInputsUnconditional.minimum_target KWReferenceCurvature.datum`. [Direct endpoint](lean/KWExistentialMinimum.lean) · [Direct theorem](lean/KWThreeInputsUnconditional.lean) · [Named datum](lean/KWReferenceCurvatureGoal.lean) · [Target and competitor definitions](lean/MinimumTarget.lean)

| Reading path | What it explains | Review scope |
| --- | --- | --- |
| [Direct Lean proof](docs/domain.md) | A lower bound controls corrections, an adjoint-domain argument eliminates the obstruction to solving, and boundary estimates give the required traces. | The corrected endpoint was accepted in review 4321 with inherited supplier qualifications. |
| [Curvature Lean proof](docs/curvature.md) | A Green identity gives symmetry on the full adjoint domain and hence the curvature inequality. A companion theorem bounds the error by the residual. | Review 4327 accepted the corrected path. The named reference corollaries inherit its partial adjoint-curvature supplier review and outstanding provenance item. |
| [Earlier conditional composition](docs/written.md) | A shorter argument shows how four scalar PDE premises and three analytic inputs give the existential statement. | The composition retains those seven premises. |

Each proof map links individual steps to source lines. The [machine-readable routes](proof/routes.json) describe the steps. The [module index](proof/modules.json) records the direct imports of the selected compiled objects. The [agent guide](AGENTS.md) explains how to trace a supplier to a theorem that uses it.

## What do the proofs depend on?

Both released minimum proofs use Lean 4.19.0, mathlib and other pinned libraries. Their import graphs include 2,620 upstream modules. Following the proofs themselves, Lean reports exactly three axioms for each endpoint. These are propositional extensionality (`propext`), classical choice (`Classical.choice`), and soundness of quotients (`Quot.sound`). The audit rules out any dependence on `sorryAx` (an admitted proof) or an extra axiom for a theorem from the literature. Each route supplies checked proofs of the KW-specific results it uses. [Axiom audit](proof/validation.json) · [Direct assembly](lean/KWThreeInputsUnconditional.lean) · [Curvature assembly](lean/KWCurvatureMinimum.lean)

The earlier written argument is conditional on **seven premises**. It draws four scalar PDE inputs from Sattinger’s barrier theorem and three estimates of Gilbarg and Trudinger. It also assumes a core lower bound, vanishing of the annihilator of the linearized range, and a calculus at the ordinary boundary. The accompanying paper follows the two released Lean proofs. It cites Kapustin and Witten for the gauge-theoretic setting and Mazzeo and Witten for the Nahm pole boundary condition with knots. [Earlier written argument](docs/written.md) · [Seven-premise theorem](proof/evidence/kw-proof-written--w-composition.lean) · [Paper](paper/kw-two-strands.pdf)

## Read the mathematical proof

The annotated paper traces both released Lean proofs and names the estimates they consume. Section 2 constructs the reference scalar using Dirichlet boxes. Section 4 derives the uniform core estimate. Section 5 shows how both routes use the same charge-one angular estimate at each knot. The direct proof tests deficiency vectors. The curvature proof treats every vector in the adjoint domain and obtains symmetry by polarization. Both finish the linear existence argument by smoothing in time and applying convexity. [Annotated paper](paper/kw-two-strands.pdf) · [Direct proof with the model calculations](paper/two-strand-direct-proof.pdf)

Sections 6–8 construct the weak correction, establish five boundary and end conclusions for one smooth representative, and prove uniqueness for physical competitors. In H1 the ordinary trace O2 restricts to each fixed loop. The limiting connection has holonomy $(-1)^n I$ for phase increment $2\pi n$, where $I$ is the identity. Section 8 also derives the curvature route’s estimate for a trial solution with a nonzero residual. The account cites individual analytic estimates where it uses them. [Main LaTeX source](paper/kw-two-strands.tex) · [Analytic arguments](paper/analytic-details.tex)

## Try the geometry first

With Python 3.11 or later, these commands run offline from the repository root.

```sh
python tools/kw.py verify
python tools/kw.py find loop holonomy
python tools/kw.py module AdmissibleDataFixture
```

[KWSeed](lean/KWSeed.lean) is a small starting point for extensions. It certifies validity of the explicit reference geometry, the nonzero profiles at the two knots and validity of the unbent geometry. Its build uses 17 project dependencies. The [fixture](lean/AdmissibleDataFixture.lean) defines the parameters, smooth profiles and cutoff bands. The [target definition](lean/MinimumTarget.lean) specifies the stronger analytic goal.

The Lake package pins Lean 4.19.0 and the mathlib revision in [lake-manifest.json](lake-manifest.json). The default target is the geometry seed. In an environment with Elan, Lake and network access, the source-build entry points are

```sh
lake exe cache get
lake build KWSeed
```

The full research target is `lake build KWResearch`. The worked example, `lake build KWExamples`, imports 5,224 historical project modules through the curvature proof. To check it using compiled dependencies, see [the endpoint check](#check-the-two-minimum-theorems). In a clean Windows build, all 5,225 historical project modules compiled from their distributed sources using pinned upstream dependencies. Both minimum theorems also passed using those fresh objects. [Source build and comparison](proof/verification.md#full-project-source-rebuild-on-windows)

## Check the two minimum theorems

The optional companion consists of 35 ZIP parts, totaling about 3.4 GiB. It contains compiled dependencies from the reference Windows build. Keep the parts together. The [part manifest](proof/replay-parts.json) lists their sizes and SHA-256 hashes. Extraction requires approximately 10 GiB. Use the matching Lean 4.19.0 toolchain. The verifier checks the imported toolchain objects by hash.

```sh
python tools/kw.py unpack ../replay ../kw-objects
python tools/kw.py seed ../kw-objects
python tools/kw.py endpoints ../kw-objects
python tools/kw.py kernel ../kw-objects
```

Use `--lean /path/to/lean` on a compile or replay command to select an executable. The seed command compiles the geometry fixture and its project dependencies from source. The endpoint command re-elaborates both endpoints, the reference geometry corollaries and the example at trust level zero against the hash-checked compiled library. It checks the transitive axioms of the original seven declarations, including the residual-error companion, and the arbitrary-profile minimum. The expected set is `propext`, `Classical.choice` and `Quot.sound`. The kernel command follows the stored proof terms for both historical endpoints and the companion and checks their declaration dependencies with the pinned Lean kernel. [Verification record](proof/verification.md)

The endpoint command also checks the [one-strand bend example](examples/OneStrandBend.lean). This downstream proof keeps both strands and sets the second amplitude to zero. The [reuse guide](docs/reuse.md) explains which hypotheses an extension needs and connects the statement to the gauge-theory literature.

## Release scope

This candidate includes the 5,225 project modules used across the two endpoints. The selected objects also import 2,620 upstream modules and 1,272 Lean toolchain modules. [Source evidence](proof/verification.md) describes how each exported file was matched. The [review snapshot](proof/reviews.json) records the endpoint decisions and the original proof-walk findings. Replaying this snapshot and certifying a new theorem are separate operations.

Four historical modules in both import graphs contain 54 admitted proof bodies. The eight audited declarations have no transitive dependency on `sorryAx`. A downstream extension can check its own proof with `#print axioms`. [Admission inventory and verification scope](proof/verification.md) · [Proof statistics](docs/proof-metrics.md) · [Declaration census (JSON)](proof/metrics.json)

In v0.1.1 the Lean 4.19.0 kernel also replayed the stored proofs of both minimum theorems and the residual companion from an empty environment at trust level zero. It reached 174,977 distinct names and accepted 173,713 kernel submissions. [Kernel replay record](proof/verification.md#frozen-proof-replay-on-november-24-2026)

The December 1 revision adds the arbitrary-profile corollary and a written finite-boundary comparison to the November 30 package **0.1.1+docs.20261130.2**. The historical review and replay records describe their respective snapshots. The geometry, estimates and solution classes are specific to the displayed target. An extension to another knot configuration needs a new datum and proofs of the corresponding hypotheses. The original project code uses the [MIT License](LICENSE). [Third-party notices](notices/README.md)

To rebuild either paper, run `pdflatex kw-two-strands.tex` or `pdflatex two-strand-direct-proof.tex` twice from `paper/`. The figures are included. The [ManimGX scenes](docs/figures/scenes.py) contain the commands to regenerate the illustrations and animations.
