import CPhysData

set_option autoImplicit false
namespace CPhysSphericalLogChartCover113
theorem spherical_log_chart_cover :
    let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ξ => Real.exp (ξ 0) •
      ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
        Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1]
    let S : Set (Fin 3 → ℝ) :=
      {ξ | 0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi}
    {z : Fin 3 → ℝ | 0 < z 2} ⊆ Φ '' S ∪ {z : Fin 3 → ℝ | z 1 = 0} := by
  dsimp only
  intro z hz
  by_cases hb : z 1 = 0
  · exact Or.inr hb
  · apply Or.inl
    let w : ℂ := ⟨z 0, z 1⟩
    have hw : w ≠ 0 := by
      intro h
      have h' := congrArg Complex.im h
      exact hb h'
    have hρ : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hρ0 : ‖w‖ ≠ 0 := ne_of_gt hρ
    obtain ⟨θ, hθ0, hθ2, hc, hs⟩ : ∃ θ : ℝ,
        0 < θ ∧ θ < 2 * Real.pi ∧
        Real.cos θ = z 0 / ‖w‖ ∧ Real.sin θ = z 1 / ‖w‖ := by
      by_cases hbpos : 0 < z 1
      · have ha : 0 < w.arg := by
          have hn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hbpos.le
          have hne : w.arg ≠ 0 := by
            intro he
            exact hb (Complex.arg_eq_zero_iff.mp he).2
          exact lt_of_le_of_ne hn (Ne.symm hne)
        refine ⟨w.arg, ha, ?_, Complex.cos_arg hw, Complex.sin_arg w⟩
        have hle := Complex.arg_le_pi w
        linarith [Real.pi_pos]
      · have hbneg : z 1 < 0 := lt_of_le_of_ne (le_of_not_gt hbpos) hb
        have ha : w.arg < 0 := Complex.arg_neg_iff.mpr hbneg
        refine ⟨w.arg + 2 * Real.pi, ?_, by linarith, ?_, ?_⟩
        · have hlo := Complex.neg_pi_lt_arg w
          linarith [Real.pi_pos]
        · simpa only [Real.cos_add_two_pi] using Complex.cos_arg hw
        · simpa only [Real.sin_add_two_pi] using Complex.sin_arg w
    let r : ℝ := Real.sqrt (‖w‖ ^ 2 + z 2 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (z 2)])
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hr2 : r ^ 2 = ‖w‖ ^ 2 + z 2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hzpos : 0 < z 2 := hz
    have hzr : z 2 < r := by nlinarith
    have hh0 : 0 < z 2 / r := div_pos hzpos hr
    have hh1 : z 2 / r < 1 := (div_lt_one hr).mpr hzr
    have hrad : 0 ≤ 1 - (z 2 / r) ^ 2 := by nlinarith
    have hratio : (‖w‖ / r) ^ 2 = 1 - (z 2 / r) ^ 2 := by
      field_simp
      nlinarith [hr2]
    have hsqrt : Real.sqrt (1 - (z 2 / r) ^ 2) = ‖w‖ / r := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (le_of_lt (div_pos hρ hr))).mp
      rw [Real.sq_sqrt hrad, hratio]
    refine ⟨![Real.log r, z 2 / r, θ], ?_, ?_⟩
    · exact ⟨hh0, hh1, hθ0, hθ2⟩
    · ext i
      fin_cases i
      · change Real.exp (Real.log r) *
          (Real.sqrt (1 - (z 2 / r) ^ 2) * Real.cos θ) = z 0
        rw [Real.exp_log hr, hsqrt, hc]
        field_simp
        ring
      · change Real.exp (Real.log r) *
          (Real.sqrt (1 - (z 2 / r) ^ 2) * Real.sin θ) = z 1
        rw [Real.exp_log hr, hsqrt, hs]
        field_simp
        ring
      · change Real.exp (Real.log r) * (z 2 / r) = z 2
        rw [Real.exp_log hr]
        field_simp
end CPhysSphericalLogChartCover113
