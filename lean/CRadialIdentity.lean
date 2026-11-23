import CRadialInterface

/-! # The radial integration-by-parts identity (Gate A, dispatch 006)

Setting fixed by `CRadialInterface`: `E` is a real Hilbert space (the angular
fibre), `G` a real normed space (the graph domain of the angular operator),
`J B : G →L[ℝ] E` with `J` the inclusion and `B` the angular operator.  **`B` is
bounded on `G` only**; it is never assumed bounded as a map `E → E`, `G` is never
identified with `E`, and `B` is never assumed finite-dimensional.

Along a radius we set `V = J ∘ U` and `W = B ∘ U` for a globally smooth
`U : ℝ → G`, so that `V′ r = J (deriv U r)`.

The main theorem `radial_ibp` records the identity **with its boundary term
explicit** on a positive compact interval `[c,d]`, `0 < c ≤ d`:

```
∫[c,d] ‖V′ + W/r‖² = ∫[c,d] ‖V′‖² + ∫[c,d] (‖W‖² + ⟪V,W⟫)/r²
                      + ⟪V d, W d⟫/d − ⟪V c, W c⟫/c
```

Everything is *derived*: the regularity and integrability of every integrand is
produced from `ContDiff ℝ ∞ U` and `r ≠ 0` on `uIcc c d`; no integration-by-parts
identity and no integrability statement is taken as a hypothesis.

The quadratic form appearing on the right is `‖B U‖² + ⟪J U, B U⟫`.  No `B²U`
occurs anywhere, so no second angular derivative and no extra domain membership
is required.

**The sign is certified, not assumed.**  Expanding `‖V′ + W/r‖²` produces the
cross term `+2⟪V′,W⟫/r`; the fundamental theorem of calculus applied to
`r ↦ ⟪V,W⟫/r` converts it into `+∫⟪V,W⟫/r²` plus the boundary term.  Hence the
`⟪V,W⟫/r²` term enters with a **plus** sign, as `radial_ibp` states.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCRadialIdentity

open MeasureTheory Set intervalIntegral KWCRadialInterface
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

variable {E G : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Pointwise algebra -/

omit [CompleteSpace E] in
/-- Expansion of the squared norm of the radial combination `V′ + W/r`.
This is where the cross term `+2⟪V′,W⟫/r` is produced; its sign is fixed by
`norm_add_sq_real` and is not chosen by hand. -/
theorem norm_sq_expand (J B : G →L[ℝ] E) (U : ℝ → G) {r : ℝ} (hr : r ≠ 0) :
    ‖J (deriv U r) + (r⁻¹ : ℝ) • (B (U r))‖ ^ 2
      = ‖J (deriv U r)‖ ^ 2
        + 2 * ⟪J (deriv U r), B (U r)⟫_ℝ / r
        + ‖B (U r)‖ ^ 2 / r ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

/-! ## The radial derivative of `⟪V,W⟫/r` -/

/-- The derivative of `r ↦ ⟪V r, W r⟫ / r` away from the origin.  The `2⟪V′,W⟫/r`
piece is exactly the cross term of `norm_sq_expand`, and the `−⟪V,W⟫/r²` piece is
what the fundamental theorem of calculus will turn into the quadratic-form term.
Uses only the symmetry hypothesis and smoothness of `U`. -/
theorem hasDerivAt_inner_div (J B : G →L[ℝ] E) (hsym : SymmetricPair J B) {U : ℝ → G}
    (hU : ∀ r, HasDerivAt U (deriv U r) r) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s => ⟪J (U s), B (U s)⟫_ℝ / s)
      (2 * ⟪J (deriv U r), B (U r)⟫_ℝ / r - ⟪J (U r), B (U r)⟫_ℝ / r ^ 2) r := by
  have h2 : HasDerivAt (fun s => ⟪J (U s), B (U s)⟫_ℝ) (2 * ⟪J (deriv U r), B (U r)⟫_ℝ) r :=
    hasDerivAt_inner J B hsym hU r
  have h := h2.div (hasDerivAt_id r) hr
  have he : (2 * ⟪J (deriv U r), B (U r)⟫_ℝ * id r - ⟪J (U r), B (U r)⟫_ℝ * 1) / id r ^ 2
      = 2 * ⟪J (deriv U r), B (U r)⟫_ℝ / r - ⟪J (U r), B (U r)⟫_ℝ / r ^ 2 := by
    simp only [id_eq]
    field_simp
    ring
  rw [he] at h
  exact h

/-! ## A1 — the general identity, boundary term explicit -/

/-- **A1.  The radial integration-by-parts identity, with the boundary term.**

For `0 < c ≤ d`, a globally smooth `U : ℝ → G`, and a symmetric pair `(J,B)`,

```
∫[c,d] ‖V′ + W/r‖² = ∫[c,d] ‖V′‖² + ∫[c,d] (‖W‖² + ⟪V,W⟫)/r²
                      + (⟪V d, W d⟫/d − ⟪V c, W c⟫/c)
```

with `V = J ∘ U`, `W = B ∘ U`, `V′ r = J (deriv U r)`.  No endpoint condition is
imposed.  All integrability is derived. -/
theorem radial_ibp (J B : G →L[ℝ] E) (hsym : SymmetricPair J B) {U : ℝ → G}
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    (∫ r in c..d, ‖J (deriv U r) + (r⁻¹ : ℝ) • (B (U r))‖ ^ 2)
      = (∫ r in c..d, ‖J (deriv U r)‖ ^ 2)
        + (∫ r in c..d, (‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2)
        + (⟪J (U d), B (U d)⟫_ℝ / d - ⟪J (U c), B (U c)⟫_ℝ / c) := by
  -- regularity, derived from smoothness of `U`
  have hdU : ∀ r, HasDerivAt U (deriv U r) r := hasDerivAt_of_contDiff hU
  have hUcont : Continuous U := hU.continuous
  have hdcont : Continuous (deriv U) := hU.continuous_deriv (by simp)
  have hne : ∀ x ∈ uIcc c d, x ≠ 0 := KWCHalfLineHardy.ne_zero_of_mem hc hcd
  have hne2 : ∀ x ∈ uIcc c d, x ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (hne x hx)
  have cVp : Continuous fun r => J (deriv U r) := J.continuous.comp hdcont
  have cV : Continuous fun r => J (U r) := J.continuous.comp hUcont
  have cW : Continuous fun r => B (U r) := B.continuous.comp hUcont
  have cIn : Continuous fun r => ⟪J (U r), B (U r)⟫_ℝ := cV.inner cW
  have cIn' : Continuous fun r => ⟪J (deriv U r), B (U r)⟫_ℝ := cVp.inner cW
  -- integrability of the four integrands, derived
  have iA : IntervalIntegrable (fun r => ‖J (deriv U r)‖ ^ 2) volume c d :=
    (cVp.norm.pow 2).intervalIntegrable c d
  have iB : IntervalIntegrable
      (fun r => 2 * ⟪J (deriv U r), B (U r)⟫_ℝ / r) volume c d :=
    (((continuous_const.mul cIn').continuousOn).div continuousOn_id hne).intervalIntegrable
  have iC : IntervalIntegrable (fun r => ‖B (U r)‖ ^ 2 / r ^ 2) volume c d :=
    (((cW.norm.pow 2).continuousOn).div ((continuous_pow 2).continuousOn) hne2).intervalIntegrable
  have iD : IntervalIntegrable
      (fun r => ⟪J (U r), B (U r)⟫_ℝ / r ^ 2) volume c d :=
    ((cIn.continuousOn).div ((continuous_pow 2).continuousOn) hne2).intervalIntegrable
  -- the fundamental theorem of calculus for `⟪V,W⟫/r`
  have hFTC : (∫ r in c..d,
        (2 * ⟪J (deriv U r), B (U r)⟫_ℝ / r - ⟪J (U r), B (U r)⟫_ℝ / r ^ 2))
      = ⟪J (U d), B (U d)⟫_ℝ / d - ⟪J (U c), B (U c)⟫_ℝ / c :=
    integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_inner_div J B hsym hdU (hne x hx)) (iB.sub iD)
  have hsplit : (∫ r in c..d,
        (2 * ⟪J (deriv U r), B (U r)⟫_ℝ / r - ⟪J (U r), B (U r)⟫_ℝ / r ^ 2))
      = (∫ r in c..d, 2 * ⟪J (deriv U r), B (U r)⟫_ℝ / r)
        - (∫ r in c..d, ⟪J (U r), B (U r)⟫_ℝ / r ^ 2) :=
    intervalIntegral.integral_sub iB iD
  -- expand the left-hand square
  have hL : (∫ r in c..d, ‖J (deriv U r) + (r⁻¹ : ℝ) • (B (U r))‖ ^ 2)
      = (∫ r in c..d, (‖J (deriv U r)‖ ^ 2
            + 2 * ⟪J (deriv U r), B (U r)⟫_ℝ / r + ‖B (U r)‖ ^ 2 / r ^ 2)) :=
    integral_congr (fun x hx => norm_sq_expand J B U (hne x hx))
  -- split the right-hand quadratic-form integral
  have hR : (∫ r in c..d, (‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2)
      = (∫ r in c..d, ‖B (U r)‖ ^ 2 / r ^ 2)
        + (∫ r in c..d, ⟪J (U r), B (U r)⟫_ℝ / r ^ 2) := by
    rw [← intervalIntegral.integral_add iC iD]
    exact integral_congr (fun x _ => add_div _ _ _)
  rw [hL, intervalIntegral.integral_add (iA.add iB) iC,
      intervalIntegral.integral_add iA iB, hR]
  linarith [hFTC, hsplit]

/-! ## A2 — zero endpoints -/

/-- **A2.  The zero-endpoint specialization.**  With `U c = 0` and `U d = 0` the
boundary term of `radial_ibp` vanishes identically. -/
theorem radial_ibp_zero_ends (J B : G →L[ℝ] E) (hsym : SymmetricPair J B) {U : ℝ → G}
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U) {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hUc : U c = 0) (hUd : U d = 0) :
    (∫ r in c..d, ‖J (deriv U r) + (r⁻¹ : ℝ) • (B (U r))‖ ^ 2)
      = (∫ r in c..d, ‖J (deriv U r)‖ ^ 2)
        + (∫ r in c..d, (‖B (U r)‖ ^ 2 + ⟪J (U r), B (U r)⟫_ℝ) / r ^ 2) := by
  have h := radial_ibp J B hsym hU hc hcd
  rw [hUc, hUd] at h
  simpa using h

/-! ## A3 — the radial change-of-field identity

**Honest label.**  What follows is the *radial-derivative part* of the future
`V = R w` bridge.  It is **not** the full spherical-coordinate theorem: no
spherical Jacobian, no angular Laplacian, and no change of variables on a
hemisphere appears here.  It is the statement that, for a field vanishing at both
ends of a positive interval, subtracting `V/r` from `V′` does not change the
Dirichlet integral along the radius. -/

omit [CompleteSpace E] in
/-- The symmetric pair used to obtain A3 from A1: inclusion `id`, operator `-id`.
Its quadratic form `‖W‖² + ⟪V,W⟫ = ‖V‖² − ‖V‖²` vanishes identically, which is
exactly why the `V/r` term disappears. -/
theorem symmetricPair_neg_id :
    SymmetricPair (ContinuousLinearMap.id ℝ E) (-ContinuousLinearMap.id ℝ E) := by
  intro x y
  simp

/-- **A3.  Radial change-of-field identity.**  For a smooth `E`-valued field
vanishing at both ends of `[c,d]`, `0 < c ≤ d`,
`∫ ‖V′ − V/r‖² = ∫ ‖V′‖²`.

This is the radial-derivative part of the `V = R w` bridge, not the full
spherical-coordinate theorem. -/
theorem radial_change_of_field {V : ℝ → E} (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hVc : V c = 0) (hVd : V d = 0) :
    (∫ r in c..d, ‖deriv V r - (r⁻¹ : ℝ) • V r‖ ^ 2)
      = ∫ r in c..d, ‖deriv V r‖ ^ 2 := by
  have h := radial_ibp_zero_ends (ContinuousLinearMap.id ℝ E)
      (-ContinuousLinearMap.id ℝ E) symmetricPair_neg_id hV hc hcd hVc hVd
  simp only [ContinuousLinearMap.id_apply] at h
  have e1 : (fun r : ℝ => ‖deriv V r
        + (r⁻¹ : ℝ) • ((-ContinuousLinearMap.id ℝ E) (V r))‖ ^ 2)
      = fun r : ℝ => ‖deriv V r - (r⁻¹ : ℝ) • V r‖ ^ 2 := by
    funext r
    simp [sub_eq_add_neg]
  have e2 : (fun r : ℝ => (‖(-ContinuousLinearMap.id ℝ E) (V r)‖ ^ 2
        + ⟪V r, (-ContinuousLinearMap.id ℝ E) (V r)⟫_ℝ) / r ^ 2)
      = fun _ : ℝ => (0 : ℝ) := by
    funext r
    simp [real_inner_self_eq_norm_sq]
  rw [e1, e2] at h
  simpa using h

/-! ## Axiom audit -/

#print axioms norm_sq_expand
#print axioms hasDerivAt_inner_div
#print axioms radial_ibp
#print axioms radial_ibp_zero_ends
#print axioms symmetricPair_neg_id
#print axioms radial_change_of_field

end KWCRadialIdentity
