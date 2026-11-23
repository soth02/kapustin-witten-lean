import KerRealA1InteriorRegularityImport759

set_option autoImplicit false
noncomputable section
open KWA3StaticSlices Set
namespace Input1RegularitySymbol

abbrev Fiber (m : ℕ) := EuclideanSpace ℝ (Fin m)

def symbol {m : ℕ} (A : Fin 3 → Fiber m →L[ℝ] Fiber m) (ξ : SpatialPoint) (u : Fiber m) :
    Fiber m := ∑ j, ξ j • A j u

private theorem normalized {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : X) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- A single positive constant applies to every real frequency and every fibre vector,
including in rank zero. The spatial norm is the original product sup norm. -/
theorem estimate {m : ℕ} (A : Fin 3 → Fiber m →L[ℝ] Fiber m)
    (hA : ∀ ξ : SpatialPoint, ξ ≠ 0 → Function.Bijective
      (fun u : Fiber m => ∑ j, ξ j • A j u)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : SpatialPoint) (u : Fiber m),
      ‖ξ‖ * ‖u‖ ≤ C * ‖∑ j, ξ j • A j u‖ := by
  let S := (Metric.sphere (0 : SpatialPoint) 1) ×ˢ (Metric.sphere (0 : Fiber m) 1)
  let F := fun p : SpatialPoint × Fiber m => ‖symbol A p.1 p.2‖
  have hc : Continuous F :=
    (continuous_finset_sum _ fun j _ =>
      ((continuous_apply j).comp continuous_fst).smul ((A j).continuous.comp continuous_snd)).norm
  have hk : IsCompact S := (isCompact_sphere ..).prod (isCompact_sphere ..)
  have hu : ∃ d : ℝ, 0 < d ∧ ∀ p ∈ S, d ≤ F p := by
    by_cases h : S.Nonempty
    · obtain ⟨p, hp, hi⟩ := hk.exists_isMinOn h hc.continuousOn
      refine ⟨F p, norm_pos_iff.mpr ?_, fun q hq => hi hq⟩
      have h₁ : p.1 ≠ 0 := by
        have hh := hp.1
        intro he
        simp [he] at hh
      have h₂ : p.2 ≠ 0 := by
        have hh := hp.2
        intro he
        simp [he] at hh
      intro hzero
      apply h₂
      apply (hA p.1 h₁).injective
      simpa only [map_zero, smul_zero, Finset.sum_const_zero] using hzero
    · exact ⟨1, zero_lt_one, fun p hp => (h ⟨p, hp⟩).elim⟩
  obtain ⟨d,hd,hh⟩ := hu
  refine ⟨d⁻¹, inv_pos.mpr hd, ?_⟩
  intro ξ u
  by_cases hx : ξ = 0
  · simp [hx, mul_nonneg (inv_nonneg.mpr hd.le) (norm_nonneg _)]
  by_cases hv : u = 0
  · simp [hv]
  have H := hh (‖ξ‖⁻¹ • ξ, ‖u‖⁻¹ • u) ⟨normalized hx, normalized hv⟩
  have eq : symbol A (‖ξ‖⁻¹ • ξ) (‖u‖⁻¹ • u) =
      (‖ξ‖⁻¹ * ‖u‖⁻¹) • symbol A ξ u := by
    simp only [symbol, Finset.smul_sum, map_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_right_comm]
  change d ≤ ‖symbol A (‖ξ‖⁻¹ • ξ) (‖u‖⁻¹ • u)‖ at H
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at H
  change ‖ξ‖ * ‖u‖ ≤ d⁻¹ * ‖symbol A ξ u‖
  have hxp : 0 < ‖ξ‖ := norm_pos_iff.mpr hx
  have hvp : 0 < ‖u‖ := norm_pos_iff.mpr hv
  field_simp [hxp.ne', hvp.ne'] at H
  field_simp [hd.ne']
  exact (le_div_iff₀ hd).mpr (by simpa [mul_comm] using (le_div_iff₀ (mul_pos hxp hvp)).mp H)

end Input1RegularitySymbol
#print axioms Input1RegularitySymbol.estimate
