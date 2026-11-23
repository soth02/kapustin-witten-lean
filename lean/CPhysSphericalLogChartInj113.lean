import CPhysData

set_option autoImplicit false
namespace CPhysSphericalLogChartInj113
theorem spherical_log_chart_injOn :
    let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ξ => Real.exp (ξ 0) •
      ![Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2),
        Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2), ξ 1]
    let S : Set (Fin 3 → ℝ) :=
      {ξ | 0 < ξ 1 ∧ ξ 1 < 1 ∧ 0 < ξ 2 ∧ ξ 2 < 2 * Real.pi}
    MeasurableSet S ∧ Set.InjOn Φ S ∧ Φ '' S ⊆ {z : Fin 3 → ℝ | 0 < z 2} := by
  intro Φ S
  have hΦ0 : ∀ ξ : Fin 3 → ℝ,
      Φ ξ 0 = Real.exp (ξ 0) * (Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2)) := by
    intro ξ; simp [Φ]
  have hΦ1 : ∀ ξ : Fin 3 → ℝ,
      Φ ξ 1 = Real.exp (ξ 0) * (Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2)) := by
    intro ξ; simp [Φ]
  have hΦ2 : ∀ ξ : Fin 3 → ℝ, Φ ξ 2 = Real.exp (ξ 0) * ξ 1 := by
    intro ξ; simp [Φ]
  refine ⟨?_, ?_, ?_⟩
  · -- S is a finite intersection of strict-inequality sets of measurable coordinates
    have m1 : Measurable (fun ξ : Fin 3 → ℝ => ξ 1) := measurable_pi_apply 1
    have m2 : Measurable (fun ξ : Fin 3 → ℝ => ξ 2) := measurable_pi_apply 2
    exact (measurableSet_lt measurable_const m1).inter
      ((measurableSet_lt m1 measurable_const).inter
        ((measurableSet_lt measurable_const m2).inter (measurableSet_lt m2 measurable_const)))
  · intro ξ hξ η hη h
    obtain ⟨hξ1, hξ1', hξ2, hξ2'⟩ := hξ
    obtain ⟨hη1, hη1', hη2, hη2'⟩ := hη
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    rw [hΦ0, hΦ0] at e0
    rw [hΦ1, hΦ1] at e1
    rw [hΦ2, hΦ2] at e2
    set a := Real.exp (ξ 0) with ha
    set b := Real.exp (η 0) with hb
    have hapos : 0 < a := Real.exp_pos _
    have hbpos : 0 < b := Real.exp_pos _
    have hsξ : Real.sqrt (1 - ξ 1 ^ 2) ^ 2 = 1 - ξ 1 ^ 2 := Real.sq_sqrt (by nlinarith)
    have hsη : Real.sqrt (1 - η 1 ^ 2) ^ 2 = 1 - η 1 ^ 2 := Real.sq_sqrt (by nlinarith)
    -- Euclidean norm squared: a^2 = b^2
    have hsq : a ^ 2 = b ^ 2 := by
      have key : (a * (Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2))) ^ 2
          + (a * (Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2))) ^ 2 + (a * ξ 1) ^ 2
          = (b * (Real.sqrt (1 - η 1 ^ 2) * Real.cos (η 2))) ^ 2
          + (b * (Real.sqrt (1 - η 1 ^ 2) * Real.sin (η 2))) ^ 2 + (b * η 1) ^ 2 := by
        rw [e0, e1, e2]
      have lξ : (a * (Real.sqrt (1 - ξ 1 ^ 2) * Real.cos (ξ 2))) ^ 2
          + (a * (Real.sqrt (1 - ξ 1 ^ 2) * Real.sin (ξ 2))) ^ 2 + (a * ξ 1) ^ 2 = a ^ 2 := by
        have := Real.cos_sq_add_sin_sq (ξ 2)
        calc _ = a ^ 2 * (Real.sqrt (1 - ξ 1 ^ 2) ^ 2 * (Real.cos (ξ 2) ^ 2 + Real.sin (ξ 2) ^ 2)
                + ξ 1 ^ 2) := by ring
          _ = a ^ 2 := by rw [this, hsξ]; ring
      have lη : (b * (Real.sqrt (1 - η 1 ^ 2) * Real.cos (η 2))) ^ 2
          + (b * (Real.sqrt (1 - η 1 ^ 2) * Real.sin (η 2))) ^ 2 + (b * η 1) ^ 2 = b ^ 2 := by
        have := Real.cos_sq_add_sin_sq (η 2)
        calc _ = b ^ 2 * (Real.sqrt (1 - η 1 ^ 2) ^ 2 * (Real.cos (η 2) ^ 2 + Real.sin (η 2) ^ 2)
                + η 1 ^ 2) := by ring
          _ = b ^ 2 := by rw [this, hsη]; ring
      rw [lξ, lη] at key
      exact key
    have hab : a = b := by
      have := (sq_eq_sq₀ hapos.le hbpos.le).mp hsq
      exact this
    have h0 : ξ 0 = η 0 := Real.exp_injective hab
    have h1 : ξ 1 = η 1 := by
      rw [← hab] at e2
      exact mul_left_cancel₀ hapos.ne' e2
    have hspos : 0 < Real.sqrt (1 - ξ 1 ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    have hc : Real.cos (ξ 2) = Real.cos (η 2) := by
      rw [← hab, ← h1] at e0
      exact mul_left_cancel₀ hspos.ne' (mul_left_cancel₀ hapos.ne' e0)
    have hs : Real.sin (ξ 2) = Real.sin (η 2) := by
      rw [← hab, ← h1] at e1
      exact mul_left_cancel₀ hspos.ne' (mul_left_cancel₀ hapos.ne' e1)
    have hcos1 : Real.cos (ξ 2 - η 2) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs]
      nlinarith [Real.cos_sq_add_sin_sq (ξ 2)]
    have hd : ξ 2 - η 2 = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp hcos1
    have h2 : ξ 2 = η 2 := by linarith
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · rintro z ⟨ξ, hξ, rfl⟩
    show 0 < Φ ξ 2
    rw [hΦ2]
    exact mul_pos (Real.exp_pos _) hξ.1
end CPhysSphericalLogChartInj113
