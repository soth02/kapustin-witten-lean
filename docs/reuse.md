# Using the two-strand theorem

Start with the two fixed, compactly supported profiles in the reference geometry. Their bend amplitudes are the two numbers you can vary. The theorem constructs the scalar background and fixes the constants before either amplitude is chosen. For every sufficiently small pair it produces a smooth correction and bounds its energy. The comparison class consists of smooth exact corrections satisfying the prescribed gauge and the fixed unweighted energy bound. Any two such corrections agree on the open half-space. [Target and comparison class](../lean/MinimumTarget.lean#L63) · [Paper, sections 2–3](../paper/kw-two-strands.pdf)

## Bend the first strand and keep the second straight

Take the amplitudes to be $(a,0)$. Both strands are still present, and the total bend size is $|a|$. One datum and one positive threshold work for every $a$ below that threshold in absolute value. The solution’s aligned energy plus weighted energy is bounded by $C|a|$. Every smooth exact correction in the prescribed gauge and unweighted ball agrees with this correction on the open half-space. [Worked Lean example](../examples/OneStrandBend.lean)

Import `KWTwoStrandReference` and use `KWTwoStrandReference.one_strand_reference`. It supplies $0<\varepsilon<1/4$, $C\ge 0$, $\rho>0$, $r>0$, and $C\rho\le r$ before you choose $a$. Its conclusion gives the actual displacement of the first curve, equality of the whole second curve with its straight version, valid geometry, and a good correction that belongs to the uniqueness ball. The proof uses `good_is_competitor` for ball membership. The example projects the original existential interface from this theorem. Run `python tools/kw.py endpoints ../kw-objects` to check both interfaces and their transitive axioms. [Reference theorems](../lean/KWTwoStrandReference.lean) · [Replay setup](../README.md#check-the-two-minimum-theorems)

## Which parts can I reuse?

| Change you want to make | Starting point | What you need to supply |
| --- | --- | --- |
| Vary either amplitude, or prescribe a relation between them | [Worked example](../examples/OneStrandBend.lean) | Show that the sum of the absolute amplitudes is below the existing threshold. |
| Use a different two-strand datum within the present definitions | [Datum and geometric hypotheses](../lean/TwoStrandApproximation.lean#L13), [general minimum theorem](../lean/KWThreeInputsUnconditional.lean) | Prove `ValidData d` and `ScalarData d` for that same `d`. The scalar package includes a PDE, a global bound and a boundary limit. The reference existence theorem supplies these for its constructed witness. |
| Bound the error of an approximate solution | [Curvature companion](../lean/KWReferenceCurvatureGoal.lean#L67) | Use its named datum, small-amplitude cutoff and fixed ball. Supply a smooth trial correction satisfying the unweighted energy bound. The augmented residual controls its distance to the solution. |
| Introduce a third strand | [Two-strand data](../lean/TwoStrandApproximation.lean), [strand limits](../lean/BoundaryConclusions.lean#L85) | The profiles and amplitudes are indexed by `Fin 2` and the centers are $+a,-a$. A third strand requires new geometry, model fields, scalar construction and estimates for that configuration. |

## Find the corresponding Lean declaration

From the repository root, these commands work offline with Python 3.11 or later. The first finds the predicate behind a physical term. The second returns records suitable for a script.

```sh
python tools/kw.py find loop holonomy
python tools/kw.py find "residual stability" --json
```

The index contains one record per selected declaration. `symbol` is the fully qualified Lean name, `module` is the direct import, and `source` and `line` locate its declaration in this snapshot (lines start at 1). `kind` distinguishes theorems from definitions and structures. `paper_sections` lists the corresponding numbered sections in the paper. Search matches complete words across names, modules, titles and summaries, ignoring capitalization and splitting identifiers at underscores and camel-case boundaries. For example, `find end` finds the condition at infinity and `find one strand` finds the worked example. With `--json` the output is an array, including an empty array when nothing matches. [Interface index](../proof/interfaces.json) · [Paper](../paper/kw-two-strands.pdf)

For the **reason** a declaration is used, inspect the [proof routes and their source-linked steps](../proof/routes.json). For the **files** needed to import it, run `python tools/kw.py module MODULE` with the index’s `module` value. For the build and review status of the endpoints, consult the [verification record](../proof/verification.md) and [review decisions](../proof/reviews.json).

## Connections to the mathematical literature

| Work | Where to compare it with this release |
| --- | --- |
| Mazzeo and Witten formulate the generalized Nahm pole boundary condition with knots and establish ellipticity and polyhomogeneous regularity. [Paper](https://arxiv.org/abs/1712.00835) | `O1` and `O2` specify ordinary boundary limits, `K1` the strand model, `H1` the limiting loop transport, and `E1` the behavior at infinity. Comparing the formulations starts with the actual fields, frames and limits in [BoundaryConclusions.lean](../lean/BoundaryConclusions.lean). Equivalence to the full polyhomogeneous expansion would require a separate argument. |
| Taubes characterizes translation-invariant half-space solutions with generalized Nahm pole asymptotics. [Paper](https://arxiv.org/abs/1903.03539) | At zero amplitude the strands are straight. A nonzero compactly supported bend can break translation symmetry along a strand. The relevant comparison is the reference solution and the specific class in which this project proves local uniqueness. [Uniqueness class](../lean/MinimumTarget.lean#L63) |
| Bleher studies adiabatic braiding and decoupled Haydys–Witten equations in the gauge-theoretic approach to Khovanov homology. [Paper](https://arxiv.org/abs/2501.01365) | Both settings involve moving singularity positions. This theorem solves the four-dimensional Kapustin–Witten boundary problem for small bends of two prescribed profiles. Identifying a Floer generator or obtaining a knot invariant would need further results. [Family and equations](../paper/kw-two-strands.tex) |
