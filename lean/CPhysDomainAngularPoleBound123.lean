import CPhysDomainAngularCartesian123

set_option autoImplicit false
namespace CPhysDomainAngularPoleBound123

/-- The azimuth-zero meridian of the unit sphere, parametrised by height. -/
noncomputable def meridian : ℝ → KWCPhys363.Cartesian :=
  fun x => ![Real.sqrt (1 - x ^ 2), 0, x]

theorem meridian_continuous : Continuous meridian := by
  unfold meridian
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using (continuous_const.sub (continuous_id.pow 2)).sqrt
  · simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  · simpa using (continuous_id : Continuous fun x : ℝ => x)

theorem spherePoint_zero_eq (h : KWCPhys363.Height) :
    KWCPhys363.spherePoint h 0 = meridian (h : ℝ) := by
  simp [KWCPhys363.spherePoint, meridian, Real.cos_zero, Real.sin_zero]

theorem p_nonneg {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ KWCPhys363.p h := by
  unfold KWCPhys363.p
  nlinarith [hh.1, hh.2]

theorem velocity_norm_le (h : ℝ) :
    ‖(![0, KWCPhys363.s h, 0] : KWCPhys363.Cartesian)‖ ≤ KWCPhys363.s h := by
  have hs : 0 ≤ KWCPhys363.s h := Real.sqrt_nonneg _
  refine (pi_norm_le_iff_of_nonneg hs).2 fun i => ?_
  fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg hs, hs]

theorem square_le (v : KWCPhys363.C24) : KWCPhys363.square v ≤ 24 * ‖v‖ ^ 2 := by
  unfold KWCPhys363.square
  calc ∑ k : Fin 24, ‖v k‖ ^ 2 ≤ ∑ _k : Fin 24, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun k _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v k) 2
    _ = 24 * ‖v‖ ^ 2 := by simp

theorem angular_of_collar (n : ℤ) (g : KWCPhys363.P) {h : ℝ}
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (h0 : g ⟨h, hh⟩ = 0) :
    KWCPhys363.angular n g h = 0 := by
  funext k
  simp [KWCPhys363.angular, KWCPhys363.extend, hh, h0, KWCPhys363.mv]

theorem domain_angular_pole_bound
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, h ∈ Set.Ioc (0 : ℝ) 1 →
      KWCPhys363.square (KWCPhys363.angular n g h) ≤ C * KWCPhys363.p h := by
  obtain ⟨F, hF, hang⟩ :=
    CPhysDomainAngularCartesian123.domain_angular_eq_cartesian n g hg
  obtain ⟨ε, hε, hcol⟩ := hg.2
  set δ : ℝ := min ε (1 / 2) with hδ
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hFd : ContinuousOn (fderiv ℝ F) KWCPhys363.positiveHeight :=
    hF.continuousOn_fderiv_of_isOpen
      CPhysDomainAngularCartesian123.positiveHeight_isOpen (by exact_mod_cast le_top)
  have hmaps : Set.MapsTo meridian (Set.Icc δ 1) KWCPhys363.positiveHeight := by
    intro x hx
    show 0 < meridian x 2
    simpa [meridian] using lt_of_lt_of_le hδpos hx.1
  obtain ⟨C1, hC1⟩ := (isCompact_Icc : IsCompact (Set.Icc δ 1)).exists_bound_of_continuousOn
    (hFd.comp meridian_continuous.continuousOn hmaps)
  set C2 : ℝ := max C1 0 with hC2
  have hC2nn : 0 ≤ C2 := le_max_right _ _
  refine ⟨24 * C2 ^ 2, by positivity, fun h hh => ?_⟩
  by_cases hlow : h < δ
  · have h0 : g ⟨h, hh⟩ = 0 := hcol ⟨h, hh⟩ (lt_of_lt_of_le hlow (min_le_left _ _))
    rw [angular_of_collar n g hh h0]
    have : KWCPhys363.square 0 = 0 := by simp [KWCPhys363.square]
    rw [this]
    exact mul_nonneg (by positivity) (p_nonneg hh)
  · have hx : h ∈ Set.Icc δ 1 := ⟨le_of_not_lt hlow, hh.2⟩
    have hbd : ‖fderiv ℝ F (meridian h)‖ ≤ C2 :=
      (hC1 h hx).trans (le_max_left _ _)
    have heq := hang ⟨h, hh⟩
    rw [spherePoint_zero_eq] at heq
    simp only at heq
    have hnorm : ‖KWCPhys363.angular n g h‖ ≤ C2 * KWCPhys363.s h := by
      rw [heq]
      calc ‖fderiv ℝ F (meridian h) ![0, KWCPhys363.s h, 0]‖
          ≤ ‖fderiv ℝ F (meridian h)‖ * ‖(![0, KWCPhys363.s h, 0] : KWCPhys363.Cartesian)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C2 * KWCPhys363.s h :=
            mul_le_mul hbd (velocity_norm_le h) (norm_nonneg _) hC2nn
    have hsq : KWCPhys363.s h ^ 2 = KWCPhys363.p h := Real.sq_sqrt (p_nonneg hh)
    calc KWCPhys363.square (KWCPhys363.angular n g h)
        ≤ 24 * ‖KWCPhys363.angular n g h‖ ^ 2 := square_le _
      _ ≤ 24 * (C2 * KWCPhys363.s h) ^ 2 := by
          gcongr
      _ = 24 * C2 ^ 2 * KWCPhys363.p h := by rw [mul_pow, hsq]; ring

end CPhysDomainAngularPoleBound123
