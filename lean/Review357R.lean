import H081L357

/-!
# Review 357 (reviewer objects): the global `Differentiable ℝ d.scalar` binder is incompatible with `H081`

`h0 = U - log (y |P|)` with `U = d.scalar`. If `d.scalar` is differentiable (hence continuous) at a point
`(x, w, 0)` over a root-free `(x, w) ∈ D`, then `h0 (x, w, y) → +∞` as `y ↓ 0`, so no `ε` bounds it on the strip.
Consequently the antecedent of `KWH081L357.multBound_of_intGrad` is unsatisfiable on every nonempty strip.
Repair: the strip-local differentiability binder (`reg081_of_local`, `multBound_of_intGrad_local`).
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWReview357R

open KWA3StaticSlices KWHEntAtoms348 KWH081L357

/-- `h0` along the vertical ray over `(x, w)`. -/
theorem h0_ray (d : KWTargetApproximation.Data) (x w y : ℝ) :
    h0 d ![x, w, y] = d.scalar (x, w, y) - Real.log (y * Real.sqrt
      ((KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w).re ^ 2 +
       (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w).im ^ 2)) := rfl

theorem ray_mem (D : Set (ℝ × ℝ)) (x w y r : ℝ) (hxw : (x, w) ∈ D) (hy : 0 < y) (hyr : y < r) :
    (![x, w, y] : SpatialPoint) ∈ strip D r :=
  ⟨hxw, hy, hyr⟩

/-- **Core obstruction.** Continuity of `d.scalar` at `(x, w, 0)` and `(x, w)` root-free make `h0` unbounded
above on the strip over any `D ∋ (x, w)`, for every `r > 0`. -/
theorem h0_unbounded (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (r : ℝ) (x w : ℝ)
    (hxw : (x, w) ∈ D) (hroot : (x, w) ≠ (d.a, 0) ∧ (x, w) ≠ (-d.a, 0)) (hr : 0 < r)
    (hc : ContinuousAt d.scalar (x, w, 0)) (B : ℝ) :
    ∃ z ∈ strip D r, B < h0 d z := by
  set c : ℝ := Real.sqrt
      ((KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w).re ^ 2 +
       (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x w).im ^ 2) with hcdef
  have hcpos : 0 < c := by
    have h := pabs_pos_of_poly_ne d (insertTime 0 ![x, w, 1]) (poly_ne d x w hroot.1 hroot.2)
    exact h
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  set s0 : ℝ := d.scalar (x, w, 0)
  set K : ℝ := B + |s0| + 2
  set y : ℝ := min (min (δ / 2) (r / 2)) (Real.exp (-K) / c)
  have hy1 : y ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hy2 : y ≤ r / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hy3 : y ≤ Real.exp (-K) / c := min_le_right _ _
  have hypos : 0 < y := lt_min (lt_min (by linarith) (by linarith)) (div_pos (Real.exp_pos _) hcpos)
  have hyc : y * c ≤ Real.exp (-K) := by
    have := mul_le_mul_of_nonneg_right hy3 hcpos.le
    rwa [div_mul_cancel₀ _ hcpos.ne'] at this
  have hlog : Real.log (y * c) ≤ -K := by
    have := Real.log_le_log (mul_pos hypos hcpos) hyc
    rwa [Real.log_exp] at this
  have hdist : dist ((x, w, y) : ℝ × ℝ × ℝ) (x, w, 0) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq, sub_zero, abs_of_pos hypos,
      max_eq_right hypos.le, max_eq_right hypos.le]
    linarith
  have hs := hball hdist
  rw [Real.dist_eq] at hs
  have hs' : s0 - 1 < d.scalar (x, w, y) := by
    have := neg_abs_le (d.scalar (x, w, y) - s0)
    linarith
  refine ⟨![x, w, y], ray_mem D x w y r hxw hypos (by linarith), ?_⟩
  rw [h0_ray, ← hcdef]
  have hK : K = B + |s0| + 2 := rfl
  have := neg_abs_le s0
  linarith

/-- The global binder of `reg081_of` refutes `H081` (any `ε`) on every nonempty strip over a root-free `D`. -/
theorem not_h081_of_differentiable (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (r ε : ℝ)
    (hroot : RootFree d D) (hs : Differentiable ℝ d.scalar) (x w : ℝ) (hxw : (x, w) ∈ D) (hr : 0 < r) :
    ¬ H081 d D r ε := by
  intro h
  obtain ⟨z, hz, hB⟩ := h0_unbounded d D r x w hxw (hroot _ hxw) hr (hs _).continuousAt ε
  have h1 := h z hz 0
  have h2 : 0 ≤ z 2 * |gH0 d z 0| := mul_nonneg hz.2.1.le (abs_nonneg _)
  have h3 := le_abs_self (h0 d z)
  linarith

/-- **Vacuity of the (c) export.** The antecedent of `KWH081L357.multBound_of_intGrad` (its `hs`, `hD`, `hroot`,
`hfin`, `hig` binders) is unsatisfiable whenever the strip over `D` is nonempty. -/
theorem multBound_of_intGrad_antecedent_false (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (C r : ℝ)
    (hD : D ⊆ Dp) (hroot : RootFree d D) (hs : Differentiable ℝ d.scalar) (hfin : EtaFinite d Dp r)
    (hig : IntGrad081 d D Dp C r) (x w : ℝ) (hxw : (x, w) ∈ D) (hr : 0 < r) : False :=
  not_h081_of_differentiable d D r _ hroot hs x w hxw hr (h081_of_intGrad d D Dp C r hD hfin hig)

/-! ## Repair: strip-local differentiability (the card's R2 "U-slice differentiability") -/

theorem slice_scalar_diff_local (d : KWTargetApproximation.Data) (p : KWStaticKWDerivatives.Point) (a : Fin 4)
    (hs : DifferentiableAt ℝ d.scalar (p 1, p 2, p 3)) :
    DifferentiableAt ℝ (KWStaticKWDerivatives.slice (KWTargetApproximation.U d) p a) (p a) := by
  have hu : DifferentiableAt ℝ (fun t => Function.update p a t) (p a) :=
    (hasDerivAt_update p a (p a)).differentiableAt
  have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun t => Function.update p a t i) (p a) :=
    fun i => differentiableAt_pi.1 hu i
  have hv : DifferentiableAt ℝ (fun t => (Function.update p a t 1, Function.update p a t 2,
      Function.update p a t 3)) (p a) := (hc 1).prodMk ((hc 2).prodMk (hc 3))
  have hq : DifferentiableAt ℝ d.scalar
      (Function.update p a (p a) 1, Function.update p a (p a) 2, Function.update p a (p a) 3) := by
    rw [Function.update_eq_self]; exact hs
  have h := hq.comp (p a) hv
  exact h

/-- **R2, strip-local**: `Reg081` from root-freeness and differentiability of `d.scalar` at strip points only. -/
theorem reg081_of_local (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (r : ℝ) (hD : RootFree d D)
    (hs : ∀ z ∈ strip D r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) : Reg081 d D r := by
  intro z hz
  refine ⟨pabs_pos_strip d D r hD z hz, fun j => ⟨slice_scalar_diff_local d _ _ (hs z hz), ?_, ?_⟩⟩
  · exact (KWScalarCoordinateBridge.hasCoordDeriv_polyRe (KWTargetApproximation.roots d) _ _).differentiableAt
  · exact (KWScalarCoordinateBridge.hasCoordDeriv_polyIm (KWTargetApproximation.roots d) _ _).differentiableAt

/-- **(c) repaired**: the export with the strip-local differentiability binder. -/
theorem multBound_of_intGrad_local (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (r : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (C G L : ℝ) (hD : D ⊆ Dp) (hroot : RootFree d D)
    (hs : ∀ z ∈ strip D r, DifferentiableAt ℝ d.scalar (z 0, z 1, z 2)) (hfin : EtaFinite d Dp r)
    (hig : IntGrad081 d D Dp C r)
    (hε0 : 0 ≤ (1 + C) * eta d Dp (5 * r / 4)) (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1)
    (hG0 : 0 ≤ G) (hL0 : 0 ≤ L) (hG : GradBound d D r G) (hθ : ThetaBranch d D r θ) (hgL : GBound D r g L) :
    KWEnergyStepC3WDNorm265.MultBound D r (24 * (2 * ((1 + C) * eta d Dp (5 * r / 4)) + (G + L) * r))
      (KWMTheta307.Mth d θ g) :=
  multBound_of_081 d D r θ g _ G L hε0 hε1 hG0 hL0 (reg081_of_local d D r hroot hs)
    (h081_of_intGrad d D Dp C r hD hfin hig) hG hθ hgL

end KWReview357R
