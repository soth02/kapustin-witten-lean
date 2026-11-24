# Small bends of two boundary strands in the Kapustin–Witten equations

KW knot scaffold is a Lean 4 and mathlib project by **Claude + Astra + Soth02**. It studies a gauge theory boundary problem with a generalized Nahm pole along two strands.

**Two straight strands lie on the boundary of a four-dimensional half-space. Give each strand a small, localized bend. The Kapustin–Witten fields can be corrected to fit the new boundary and still solve the equations.** For this reference geometry the proof gives a bound on the correction. Any two smooth solutions in the specified gauge and energy ball agree throughout the open half-space.

[Illustrated introduction](docs/guide.md) · [Mathematical proof following Lean (PDF)](paper/kw-two-strands.pdf) · [LaTeX source](paper/kw-two-strands.tex) · [Lean theorem](lean/KWExistentialMinimum.lean)

[Apply the theorem to a bend](docs/reuse.md) · [Searchable Lean interfaces](proof/interfaces.json) · [Theorem index for agents](llms.txt) · [Cite the software](CITATION.cff)

[![Oblique boundary view of two strands at x = +4 and x = −4, each with a localized bend.](docs/figures/boundary-bends.png)](docs/guide.md)

## What is proved?

The straight strands sit at transverse positions +4 and −4. Each has a fixed smooth bend profile and its own amplitude. One datum supplies the geometry, a scalar function satisfying the background equation, and the following guarantee. There are constants fixed **before** the amplitudes are chosen such that every sufficiently small pair of bends admits a smooth correction. Its aligned energy plus its weighted energy is at most a fixed constant times the sum of the absolute amplitudes. The corrected fields satisfy the gauge condition, the full equations, and the specified limits at the ordinary boundary, at the strands, around loops, and at infinity.

Uniqueness compares smooth exact corrections in the same gauge inside a fixed **unweighted** energy ball. The constructed correction lies in that ball. The term *minimum target* names this list of required conclusions. The result concerns the chosen two-strand family. Other knot configurations require their own data and estimates.

## Read the statement

```lean
∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d
```

Read the [direct endpoint](lean/KWExistentialMinimum.lean) alongside the [definitions of the target, a good correction, and a competitor](lean/MinimumTarget.lean). The same `d` occurs in all three claims. The proof constructs a scalar on the reference geometry and inserts it into the datum used by the bend theorem.

| Reading path | What it explains | Review scope |
| --- | --- | --- |
| [Direct Lean proof](docs/domain.md) | A lower bound controls corrections, an adjoint-domain argument eliminates the obstruction to solving, and boundary estimates give the required traces. | The corrected endpoint was accepted in review 4321 with inherited supplier qualifications. |
| [Curvature Lean proof](docs/curvature.md) | A curvature estimate replaces the spatial adjoint-domain step. A companion theorem controls error by the residual. | Theorem review 4325 was partial. Review 4327 accepted the corrected path. |
| [Earlier conditional composition](docs/written.md) | A shorter argument shows how four scalar PDE premises and three analytic inputs give the existential statement. | The composition retains those seven premises. |

Each proof map links individual steps to source lines. The [machine-readable routes](proof/routes.json) describe the steps. The [module index](proof/modules.json) records the direct imports of the selected compiled objects. The [agent guide](AGENTS.md) explains how to trace a supplier to a theorem that uses it.

## Read the mathematical proof

The [paper](paper/kw-two-strands.pdf) presents both released Lean proofs in mathematical prose. Section 2 constructs the reference scalar using Dirichlet boxes. Section 4 derives the uniform core estimate. Section 5 gives the two arguments that eliminate a possible obstruction to solving the linearized equation. The direct proof identifies the spatial adjoint domain. The curvature proof controls its squared norm along a smoothed solution. Both use convolution in time and convexity.

Sections 6–8 construct the weak correction, recover all five limits for one smooth representative, and prove uniqueness for physical competitors. Section 8 also derives the curvature route’s estimate for a trial solution with a nonzero residual. Section 9 lists the Lean files for these steps and the replay command. The [main LaTeX source](paper/kw-two-strands.tex) includes the [mathematical proof sections](paper/analytic-details.tex).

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

The full source-build target is `lake build KWResearch`. A clean Lake rebuild of the full research target is still open. See [verification](proof/verification.md) for the checks performed on this release candidate.

## Check the two minimum theorems

The optional companion consists of 35 ZIP parts, totaling about 3.4 GiB. It contains compiled dependencies from the reference Windows build. Keep the parts together. The [part manifest](proof/replay-parts.json) lists their sizes and SHA-256 hashes. Extraction requires approximately 10 GiB. Use the matching Lean 4.19.0 toolchain. The verifier checks the imported toolchain objects by hash.

```sh
python tools/kw.py unpack ../replay ../kw-objects
python tools/kw.py seed ../kw-objects
python tools/kw.py endpoints ../kw-objects
```

Use `--lean /path/to/lean` on the last two commands to select an executable. The seed command compiles every project dependency of the geometry fixture from source against the frozen upstream objects. The endpoint command re-elaborates both endpoint files against the frozen compiled library at trust level zero, applies each theorem to the displayed existential, and checks both transitive axiom reports. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

The endpoint command also checks the [one-strand bend example](examples/OneStrandBend.lean). This downstream proof keeps both strands and sets the second amplitude to zero. The [reuse guide](docs/reuse.md) explains which hypotheses an extension needs and connects the statement to the gauge-theory literature.

## Release scope

This candidate includes the 5,225 project modules used across the two endpoints. The selected objects also import 2,620 upstream modules and 1,272 Lean toolchain modules. [Source evidence](proof/verification.md) describes how each exported file was matched. The [review snapshot](proof/reviews.json) records the endpoint decisions and the original proof-walk findings. Replaying this snapshot and certifying a new theorem are separate operations.

The geometry, estimates and solution classes are specific to the displayed target. An extension to another knot configuration needs a new datum and proofs of the corresponding hypotheses. The project-code license is an owner decision for publication. Third-party notices are under [notices](notices/README.md).

To rebuild the paper, run `pdflatex kw-two-strands.tex` twice from `paper/`. The figures are included. The [ManimGX scenes](docs/figures/scenes.py) contain the commands to regenerate the illustrations and animations.
