# Using the two-strand theorem

Choose two smooth compactly supported real profiles, one for each strand. Import `KWFixedProfiles` and apply `KWFixedProfiles.minimum b hb`, where `hb` supplies smoothness and compact support for each profile. The theorem uses the constructed reference scalar and fixes a threshold for the chosen profiles. For every sufficiently small amplitude pair it produces a smooth correction and bounds its energy. Any two smooth exact corrections in the prescribed gauge and unweighted energy ball agree on the open half-space. [Arbitrary-profile theorem](../lean/KWFixedProfiles.lean) · [Comparison class](../lean/MinimumTarget.lean#L63) · [Paper, sections 2–3](../paper/kw-two-strands.pdf)

## Bend the first strand and keep the second straight

Take the amplitudes to be $(a,0)$. Both strands are still present, and the total bend size is $|a|$. One datum and one positive threshold work for every $a$ below that threshold in absolute value. The solution’s aligned energy plus weighted energy is bounded by $C|a|$. Every smooth exact correction in the prescribed gauge and unweighted ball agrees with this correction on the open half-space. [Worked Lean example](../examples/OneStrandBend.lean)

Import `KWTwoStrandReference` and use `KWTwoStrandReference.one_strand_reference`. It supplies $0<\varepsilon<1/4$, $C\ge 0$, $\rho>0$, $r>0$, and $C\rho\le r$ before you choose $a$. Its conclusion gives the actual displacement of the first curve, equality of the whole second curve with its straight version, valid geometry, and a good correction that belongs to the uniqueness ball. The proof uses `good_is_competitor` for ball membership. The example projects the original existential interface from this theorem. Run `python tools/kw.py endpoints ../kw-objects` to check both interfaces and their transitive axioms. [Reference theorems](../lean/KWTwoStrandReference.lean) · [Replay setup](../README.md#check-the-two-minimum-theorems)

## Which parts can I reuse?

| Change you want to make | Starting point | What you need to supply |
| --- | --- | --- |
| Vary either amplitude, or prescribe a relation between them | [Worked example](../examples/OneStrandBend.lean) | Show that the sum of the absolute amplitudes is below the existing threshold. |
| Change only the bend profiles | [Arbitrary-profile minimum](../lean/KWFixedProfiles.lean) | Supply smoothness and compact support of both functions. The reference scalar still applies. |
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
| Mazzeo and Witten prove local regularity at the ordinary boundary and at a knot. [Knot theorem 9.6](https://arxiv.org/pdf/1712.00835#page=49) · [Ordinary Proposition 5.9](https://arxiv.org/pdf/1311.3167#page=55) | The written comparison identifies the local model, background gauge and mixed radial/angular estimate for this solution. It applies the published theorems to obtain local polyhomogeneous expansions. The Lean endpoint has its own five explicit limits. [Written proof](../paper/boundary-comparison.tex) · [Lean definitions](../lean/BoundaryConclusions.lean) |
| He and Mazzeo construct reduced solutions for any positive divisor on the plane. [Theorem 1.2](https://msp.org/gt/2019/23-5/gt-v23-n5-p06-p.pdf#page=4) | The static divisor is the pair of points at +4 and −4. The four-dimensional theorem allows their displacements to vary with the longitudinal coordinate. |
| Taubes characterizes translation-invariant half-space solutions with generalized Nahm pole asymptotics. [Paper](https://arxiv.org/abs/1903.03539) | At zero amplitude the strands are straight. A nonzero compactly supported bend can break translation symmetry along a strand. The relevant comparison is the reference solution and the specific class in which this project proves local uniqueness. [Uniqueness class](../lean/MinimumTarget.lean#L63) |
| Bleher studies adiabatic braiding and decoupled Haydys–Witten equations in the gauge-theoretic approach to Khovanov homology. [Paper](https://arxiv.org/abs/2501.01365) | Both settings involve moving singularity positions. This theorem solves the four-dimensional Kapustin–Witten boundary problem for small bends of two prescribed profiles. Identifying a Floer generator or obtaining a knot invariant would need further results. [Family and equations](../paper/kw-two-strands.tex) |
