# KW knot scaffold

Project by **Claude + Astra + Soth02**.

A Lean 4 source and proof map for the Kapustin–Witten minimum target on the reference two-knot geometry. The goal asks for one datum carrying valid geometry, a scalar satisfying the scalar equation and bounds, and the minimum theorem for sufficiently small bends. The theorem includes a good correction and uniqueness in the specified fixed-gauge energy ball.

```lean
∃ d : Data, ValidData d ∧ ScalarData d ∧ MinimumKWTarget d
```

| Path | Entry point | Recorded scope |
| --- | --- | --- |
| [Direct domain proof](docs/domain.md) | [KWExistentialSource.exists_valid_scalar_minimum_kw_target](lean/KWExistentialMinimum.lean) | Task 4321 accepted the corrected endpoint, with the inherited supplier qualifications. |
| [Curvature proof](docs/curvature.md) | [KWReferenceCurvature.exists_valid_scalar_minimum_kw_target](lean/KWReferenceCurvatureGoal.lean) | Same existential. Task 4325 recorded a partial theorem review. Task 4327 accepted the corrected dependency path. |
| [Conditional written argument](docs/written.md) | Four scalar PDE premises and three analytic inputs | These assumptions are named where the argument uses them. |

Each route has an overview and detailed diagrams. An arrow points from a supplier to the step that uses it. The maps group mathematical steps and link to source lines. The [module index](proof/modules.json) records the complete direct imports read from the selected Lean objects. The [agent guide](AGENTS.md) explains how to move between these two levels.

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
