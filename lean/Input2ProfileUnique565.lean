import Input2PerModeNormGap554

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal

namespace Input2ProfileUnique565

/-- PROFILE-UNIQUE: two `L²` classes on the upper hemisphere whose strongly measurable
representatives have the same pointwise phase-`k` twisted chart profile `v` on `Ioo 0 1` are
equal (accepted `norm_sq_eq_profile` at `x - x'`, `Xt - Xt'`, profile `0`). -/
theorem profile_unique
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hWc : Continuous W)
    (hWn : ∀ (s : ℝ) (z : EuclideanSpace ℂ (Fin 8 × Fin 3)), ‖W s z‖ = ‖z‖)
    (k : ℤ)
    (x x' : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (Xt Xt' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hXt : StronglyMeasurable Xt) (hXt' : StronglyMeasurable Xt')
    (hXtx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x)
    (hXtx' : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt' (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x')
    (v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hv : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      CirclePairing1416.phase k θ • W (-θ) (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) = v b)
    (hv' : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      CirclePairing1416.phase k θ • W (-θ) (Xt' ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) = v b) :
    x = x' := by
  -- the difference of the two representatives is strongly measurable
  have hX : StronglyMeasurable (Xt - Xt') := hXt.sub hXt'
  -- and represents the difference of the two classes
  have hXx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (Xt - Xt') (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑(x - x') := by
    filter_upwards [hXtx, hXtx', MeasureTheory.Lp.coeFn_sub x x'] with n h1 h2 h3
    rw [h3, Pi.sub_apply, Pi.sub_apply, ← h1, ← h2]
  -- its pointwise twisted chart profile is identically zero on `Ioo 0 1`
  have hv0 : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      CirclePairing1416.phase k θ • W (-θ) ((Xt - Xt') ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
        (fun _ : ℝ => (0 : EuclideanSpace ℂ (Fin 8 × Fin 3))) b := by
    intro b hb θ
    rw [Pi.sub_apply, map_sub, smul_sub, hv b hb θ, hv' b hb θ, sub_self]
  -- the accepted norm identity at `x - x'`, representative `Xt - Xt'`, profile `0`
  have h := Input2PerModeNormGap554.norm_sq_eq_profile hmap W hWc hWn k (x - x') (Xt - Xt') hX hXx
    (fun _ : ℝ => (0 : EuclideanSpace ℂ (Fin 8 × Fin 3))) hv0
  have h0 : ‖x - x'‖ ^ 2 = 0 := by
    rw [h]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      MeasureTheory.integral_zero, mul_zero]
  have h1 : ‖x - x'‖ = 0 := (pow_eq_zero_iff two_ne_zero).mp h0
  exact sub_eq_zero.mp (norm_eq_zero.mp h1)

end Input2ProfileUnique565
