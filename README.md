# KW knot scaffold

Project by **Claude + Astra + Soth02**.

**Two straight strands lie on the boundary of a four-dimensional half-space. Give each strand a small, localized bend. The Kapustin–Witten fields can be corrected to fit the new boundary and still solve the equations.** For this reference geometry the proof gives a bound on the correction. Any two smooth solutions in the specified gauge and energy ball agree throughout the open half-space.

[Illustrated introduction](docs/guide.md) · [Written proof and analytic chapters (PDF)](paper/kw-two-strands.pdf) · [LaTeX source](paper/kw-two-strands.tex) · [Lean theorem](lean/KWExistentialMinimum.lean)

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
| [Conditional written proof](docs/written.md) | A shorter argument shows how four scalar PDE premises and three analytic inputs give the existential statement. | Those seven premises remain explicit in this written route. |

Each proof map links individual steps to source lines. The [module index](proof/modules.json) records the direct imports of the selected compiled objects. The [agent guide](AGENTS.md) explains how to trace a supplier to a theorem that uses it.

## Follow the written and Lean proofs

Sections 4 and 5 of the [paper](paper/kw-two-strands.pdf) give the argument in order. Explicit lower and upper barriers trap a scalar solution. A two-centre estimate on spatial slices and a zero-annihilator argument produce a bounded inverse. A weighted perturbation and a contraction then correct the bent fields. The proof recovers the five limits and compares arbitrary smooth competitors in the unweighted energy ball.

Read Appendix A for the angular-domain and ordinary-boundary inputs used in the manuscript. Appendices B through F give the model fields, scalar bounds, linear estimates and two-bend construction. Section 6 walks through the Lean proof from its scalar witness to a smooth correction. It traces the three inputs, explains how the direct and curvature proofs each eliminate the same obstruction, and shows how a bound on the residual gives the curvature route its additional error estimate. The section also identifies the seven premises of the checked written implication. The source consists of the [main paper](paper/kw-two-strands.tex) and its [analytic chapters](paper/analytic-details.tex).

## Try the geometry first

With Python 3.11 or later, these commands run offline from the repository root.

```sh
python tools/kw.py verify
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

## Release scope

This candidate includes the 5,225 project modules used across the two endpoints. The selected objects also import 2,620 upstream modules and 1,272 Lean toolchain modules. [Source evidence](proof/verification.md) describes how each exported file was matched. The [review snapshot](proof/reviews.json) records the endpoint decisions and the original proof-walk findings. Replaying this snapshot and certifying a new theorem are separate operations.

The geometry, estimates and solution classes are specific to the displayed target. An extension to another knot configuration needs a new datum and proofs of the corresponding hypotheses. The project-code license is an owner decision for publication. Third-party notices are under [notices](notices/README.md).

To rebuild the paper, run `pdflatex kw-two-strands.tex` twice from `paper/`. The figures are included. The [ManimGX scenes](docs/figures/scenes.py) contain the commands to regenerate the illustrations and animations.
