import CPhysDomainPoleJet122

set_option autoImplicit false
namespace CPhysDomainPoleJetBound122

open KWCPhys363

/-- This converts the finite Pi sup norm to the literal sum of squares. -/
theorem square_le_norm (v : C24) : square v ≤ 24 * ‖v‖ ^ 2 := by
  calc
    square v ≤ ∑ _k : Fin 24, ‖v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      have hk := norm_le_pi_norm v k
      nlinarith [norm_nonneg (v k), norm_nonneg v]
    _ = 24 * ‖v‖ ^ 2 := by simp

theorem square_le_of_norm_le (v : C24) (B : ℝ) (hB : 0 ≤ B)
    (hv : ‖v‖ ≤ B) : square v ≤ 24 * B ^ 2 := by
  have hs : ‖v‖ ^ 2 ≤ B ^ 2 := by nlinarith [norm_nonneg v]
  exact (square_le_norm v).trans (mul_le_mul_of_nonneg_left hs (by norm_num))

/-- Only the compact arc is bounded here; no height derivative or collar is asserted. -/
theorem compact_arc_bounds (F : Cartesian → C24)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F positiveHeight)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C0 C1 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧
      ∀ h ∈ Set.Icc δ 1,
        ‖F ![Real.sqrt (1 - h ^ 2), 0, h]‖ ≤ C0 ∧
        ‖fderiv ℝ F ![Real.sqrt (1 - h ^ 2), 0, h]‖ ≤ C1 := by
  let γ : ℝ → Cartesian := fun h => ![Real.sqrt (1 - h ^ 2), 0, h]
  have hc : Continuous γ := by
    apply continuous_pi
    intro k
    fin_cases k
    · simpa [γ] using Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_id.pow 2))
    · simpa [γ] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · simpa [γ] using (continuous_id : Continuous (fun h : ℝ => h))
  have hK : IsCompact (γ '' Set.Icc δ 1) := isCompact_Icc.image hc
  have hsub : γ '' Set.Icc δ 1 ⊆ positiveHeight := by
    rintro z ⟨h, hh, rfl⟩
    change 0 < (γ h) 2
    simpa [γ] using lt_of_lt_of_le hδ hh.1
  have hopen : IsOpen positiveHeight :=
    isOpen_lt continuous_const (continuous_apply 2)
  obtain ⟨B0, hb0⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hsub)
  obtain ⟨B1, hb1⟩ := hK.exists_bound_of_continuousOn
    ((hF.continuousOn_fderiv_of_isOpen hopen (by simp)).mono hsub)
  refine ⟨max B0 0, max B1 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro h hh
  exact ⟨(hb0 _ (Set.mem_image_of_mem γ hh)).trans (le_max_left _ _),
    (hb1 _ (Set.mem_image_of_mem γ hh)).trans (le_max_left _ _)⟩

theorem collar_extend_zero (g : P) (ε : ℝ)
    (hcol : ∀ x : Height, (x : ℝ) < ε → g x = 0)
    (h : ℝ) (hh : h < ε) : extend g h = 0 := by
  unfold extend
  split_ifs with hx
  · exact hcol ⟨h, hx⟩ hh
  · rfl

theorem collar_heightDeriv_zero (g : P) (ε : ℝ)
    (hcol : ∀ x : Height, (x : ℝ) < ε → g x = 0)
    (h : ℝ) (hh : h < ε) : heightDeriv g h = 0 := by
  funext k
  have he : (fun x => extend g x k) =ᶠ[nhds h] (fun _ : ℝ => (0 : ℂ)) := by
    filter_upwards [isOpen_Iio.mem_nhds hh] with x hx
    exact congrFun (collar_extend_zero g ε hcol x hx) k
  change deriv (fun x => extend g x k) h = 0
  rw [he.deriv_eq]
  simp

/-- The singular meridian speed has a bounded square after multiplication by p. -/
theorem weighted_velocity (h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    p h * ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖ ^ 2 ≤ 1 := by
  have hp : 0 < 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
  have hs : 0 < Real.sqrt (1 - h ^ 2) := Real.sqrt_pos.2 hp
  have hsq : (Real.sqrt (1 - h ^ 2)) ^ 2 = 1 - h ^ 2 :=
    Real.sq_sqrt (le_of_lt hp)
  have hs1 : Real.sqrt (1 - h ^ 2) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (1 - h ^ 2), sq_nonneg h]
  have hn : ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖ ≤
      1 / Real.sqrt (1 - h ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (le_of_lt (one_div_pos.mpr hs))).2
    intro k
    fin_cases k
    · change ‖-(h / Real.sqrt (1 - h ^ 2))‖ ≤ 1 / Real.sqrt (1 - h ^ 2)
      rw [norm_neg, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_of_lt (div_pos hh.1 hs))]
      exact div_le_div_of_nonneg_right (le_of_lt hh.2) (le_of_lt hs)
    · change ‖(0 : ℝ)‖ ≤ 1 / Real.sqrt (1 - h ^ 2)
      simpa using le_of_lt (one_div_pos.mpr hs)
    · change ‖(1 : ℝ)‖ ≤ 1 / Real.sqrt (1 - h ^ 2)
      rw [norm_one]
      exact (le_div_iff₀ hs).2 (by simpa using hs1)
  have hscaled : Real.sqrt (1 - h ^ 2) *
      ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hn (le_of_lt hs)
    simpa [ne_of_gt hs] using hm
  calc
    p h * ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖ ^ 2 =
        (Real.sqrt (1 - h ^ 2) *
          ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖) ^ 2 := by
      rw [mul_pow, hsq]
      rfl
    _ ≤ 1 := by
      have hn0 := norm_nonneg (![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)
      have hm0 := mul_nonneg (le_of_lt hs) hn0
      nlinarith

theorem domain_pole_jet_bound
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
      KWCPhys363.square (KWCPhys363.extend g h) ≤ C ∧
        KWCPhys363.p h * KWCPhys363.square (KWCPhys363.heightDeriv g h) ≤ C := by
  obtain ⟨F, hF, hFg⟩ := CPhysDomainPoleJet122.domain_extend_cartesian_curve n g hg
  obtain ⟨ε, hε, hcol⟩ := hg.2
  let δ : ℝ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  obtain ⟨C0, C1, hC0, hC1, hbound⟩ := compact_arc_bounds F hF δ hδ
  refine ⟨24 * (C0 ^ 2 + C1 ^ 2), by positivity, ?_⟩
  intro h hh
  by_cases hl : h < δ
  · have he : h < ε := lt_of_lt_of_le hl (min_le_left _ _)
    rw [collar_extend_zero g ε hcol h he, collar_heightDeriv_zero g ε hcol h he]
    simp only [square, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, mul_zero]
    constructor <;> positivity
  · have hi : h ∈ Set.Icc δ 1 := ⟨le_of_not_gt hl, le_of_lt hh.2⟩
    obtain ⟨hb0, hb1⟩ := hbound h hi
    obtain ⟨he, hd⟩ := hFg h hh
    have hv := square_le_of_norm_le (F ![Real.sqrt (1 - h ^ 2), 0, h]) C0 hC0 hb0
    have hn : ‖fderiv ℝ F ![Real.sqrt (1 - h ^ 2), 0, h]
        ![-(h / Real.sqrt (1 - h ^ 2)), 0, 1]‖ ≤
        C1 * ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _))
    have hjet := square_le_of_norm_le
      (fderiv ℝ F ![Real.sqrt (1 - h ^ 2), 0, h]
        ![-(h / Real.sqrt (1 - h ^ 2)), 0, 1])
      (C1 * ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖)
      (mul_nonneg hC1 (norm_nonneg _)) hn
    have hp : 0 ≤ p h := by unfold p; nlinarith [hh.1, hh.2]
    have hw : p h * square (heightDeriv g h) ≤ 24 * C1 ^ 2 := by
      rw [hd]
      calc
        _ ≤ p h * (24 * (C1 *
            ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖) ^ 2) :=
          mul_le_mul_of_nonneg_left hjet hp
        _ = (24 * C1 ^ 2) * (p h *
            ‖(![-(h / Real.sqrt (1 - h ^ 2)), 0, 1] : Cartesian)‖ ^ 2) := by ring
        _ ≤ (24 * C1 ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (weighted_velocity h hh) (by positivity)
        _ = 24 * C1 ^ 2 := mul_one _
    rw [he]
    constructor
    · nlinarith [sq_nonneg C1]
    · nlinarith [sq_nonneg C0]

end CPhysDomainPoleJetBound122
