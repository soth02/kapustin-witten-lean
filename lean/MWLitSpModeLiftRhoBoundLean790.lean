import MWLitSpModeContract784
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace MWLitSpModeLiftRhoBoundLean790
open Set Filter MeasureTheory
open scoped Topology
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 MWLitSpModeContract784

/-! ## L1: Flattening inverse isometry on `KWFmu370.St` -/

theorem norm_flat_symm (v : Fin 24 → ℝ) :
    ‖(KWXprimeU0.flat.symm v : KWFmu370.St)‖ = ‖v‖ := by
  have h := KWXprimeU0.norm_flat (KWXprimeU0.flat.symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem flat_symm_sub (v v' : Fin 24 → ℝ) :
    (KWXprimeU0.flat.symm v : KWFmu370.St) - KWXprimeU0.flat.symm v' =
      KWXprimeU0.flat.symm (v - v') :=
  (KWXprimeU0.flat.symm.map_sub v v').symm

/-! ## L2: Profile slot bounds from `ModeProfileRhoBound` -/

theorem nonneg_of_modeProfileRhoBound {C : ℝ} {w : ℝ → ModeState}
    (hw : ModeProfileRhoBound C w) : 0 ≤ C :=
  (norm_nonneg (w 1)).trans (hw.1 1 ⟨by norm_num, by norm_num⟩)

theorem norm_profile_slot_le {C : ℝ} {w : ℝ → ModeState} (hw : ModeProfileRhoBound C w)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 4) (i : Fin 2) :
    ‖w y i‖ ≤ C :=
  (norm_le_pi_norm (w y) i).trans (hw.1 y hy)

theorem norm_profile_slot_sub_le {C : ℝ} {w : ℝ → ModeState} (hw : ModeProfileRhoBound C w)
    {y y' : ℝ} (hy : y ∈ Ioo (0 : ℝ) 4) (hy' : y' ∈ Ioo (0 : ℝ) 4)
    (hd : |y - y'| ≤ y / 2) (i : Fin 2) :
    ‖w y i - w y' i‖ ≤ C * (|y - y'| / y) ^ (1 / 3 : ℝ) := by
  have h1 : ‖w y i - w y' i‖ ≤ ‖w y - w y'‖ := by
    simpa only [Pi.sub_apply] using norm_le_pi_norm (w y - w y') i
  exact h1.trans (hw.2 y hy y' hy' hd)

/-! ## L3: Trigonometric 1-Lipschitz estimates -/

theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos]
  have h1 : |-2 * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)| =
      2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1]
  have h2 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one ((a + b) / 2)
  have h3 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h4 : |(a - b) / 2| = |a - b| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h5 : 0 ≤ |Real.sin ((a - b) / 2)| := abs_nonneg _
  calc 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
      ≤ 2 * 1 * |(a - b) / 2| := by
        refine mul_le_mul ?_ h3 h5 (by positivity)
        linarith
    _ = |a - b| := by rw [h4]; ring

theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin]
  have h1 : |2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2)| =
      2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1]
  have h2 : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one ((a + b) / 2)
  have h3 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h4 : |(a - b) / 2| = |a - b| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h5 : 0 ≤ |Real.cos ((a + b) / 2)| := abs_nonneg _
  calc 2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
      ≤ 2 * |(a - b) / 2| * 1 := by
        refine mul_le_mul ?_ h2 h5 (by positivity)
        linarith
    _ = |a - b| := by rw [h4]; ring

/-! ## L4: Tangential phase Lipschitz bound -/

theorem abs_point_sub_le_dist (p q : Point) (i : Fin 4) : |p i - q i| ≤ dist p q := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist p q i

theorem xiL1_nonneg (n : Fin 3 → ℤ) : 0 ≤ xiL1 n :=
  Finset.sum_nonneg (fun j _ => abs_nonneg (xi n j))

theorem abs_phase_sub_le (n : Fin 3 → ℤ) (p q : Point) :
    |phase n p - phase n q| ≤ xiL1 n * dist p q := by
  unfold phase xiL1
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_point_sub_le_dist p q j.castSucc) (abs_nonneg (xi n j))

/-! ## L5: Scale conversion on `Q0box 0` -/

theorem abs_y_sub_le_half {p q : Point} (hd : dist p q ≤ p 3 / 2) :
    |p 3 - q 3| ≤ p 3 / 2 :=
  (abs_point_sub_le_dist p q 3).trans hd

theorem rpow_y_sub_div_le {p q : Point} (hp : p ∈ Q0box 0) :
    (|p 3 - q 3| / p 3) ^ (1 / 3 : ℝ) ≤ (dist p q / p 3) ^ (1 / 3 : ℝ) := by
  have hy : 0 < p 3 := hp.2.1
  have hdiv : |p 3 - q 3| / p 3 ≤ dist p q / p 3 := by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right (abs_point_sub_le_dist p q 3) (inv_nonneg.2 hy.le)
  exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hy.le) hdiv (by norm_num)

theorem dist_le_four_mul_rpow {p q : Point} (hp : p ∈ Q0box 0) (hd : dist p q ≤ p 3 / 2) :
    dist p q ≤ 4 * (dist p q / p 3) ^ (1 / 3 : ℝ) := by
  have hy0 : 0 < p 3 := hp.2.1
  have hy4 : p 3 < 4 := hp.2.2
  have hd0 : 0 ≤ dist p q := dist_nonneg
  have ht0 : 0 ≤ dist p q / p 3 := div_nonneg hd0 hy0.le
  have h_le_y : dist p q ≤ p 3 := by linarith
  have ht1 : dist p q / p 3 ≤ 1 := by
    calc dist p q / p 3 = dist p q * (p 3)⁻¹ := div_eq_mul_inv _ _
      _ ≤ p 3 * (p 3)⁻¹ := mul_le_mul_of_nonneg_right h_le_y (inv_nonneg.2 hy0.le)
      _ = 1 := mul_inv_cancel₀ hy0.ne'
  have hrpow : dist p q / p 3 ≤ (dist p q / p 3) ^ (1 / 3 : ℝ) :=
    Real.self_le_rpow_of_le_one ht0 ht1 (by norm_num)
  have hd_eq : dist p q = p 3 * (dist p q / p 3) := by
    rw [mul_div_cancel₀ _ hy0.ne']
  calc dist p q = p 3 * (dist p q / p 3) := hd_eq
    _ ≤ 4 * (dist p q / p 3) := mul_le_mul_of_nonneg_right hy4.le ht0
    _ ≤ 4 * (dist p q / p 3) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hrpow (by norm_num)

/-! ## Case `n = 0` (T2: factor 1) -/

theorem xi_zero (j : Fin 3) : xi 0 j = 0 := by
  simp [xi]

theorem phase_zero (p : Point) : phase 0 p = 0 := by
  simp [phase, xi_zero]

theorem embedModeProfile_zero (w : ℝ → ModeState) (p : Point) :
    embedModeProfile 0 w p = KWXprimeU0.flat.symm (w (p 3) 0) := by
  simp [embedModeProfile, phase_zero]

theorem modeLiftFactor_zero : modeLiftFactor 0 = 1 := rfl

theorem mode_lift_rhoBound_zero (w : ℝ → ModeState) (C : ℝ) (hC : 0 ≤ C)
    (hw : ModeProfileRhoBound C w) :
    KWFprime255.RhoBound (modeLiftFactor 0 * C) (embedModeProfile 0 w) := by
  rw [modeLiftFactor_zero, one_mul]
  refine ⟨fun p hp => ?_, fun p hp q hq hd => ?_⟩
  · rw [embedModeProfile_zero, norm_flat_symm]
    exact norm_profile_slot_le hw hp.2 0
  · rw [embedModeProfile_zero, embedModeProfile_zero, flat_symm_sub, norm_flat_symm]
    have h1 : ‖w (p 3) 0 - w (q 3) 0‖ ≤ C * (|p 3 - q 3| / p 3) ^ (1 / 3 : ℝ) :=
      norm_profile_slot_sub_le hw hp.2 hq.2 (abs_y_sub_le_half hd) 0
    exact h1.trans (mul_le_mul_of_nonneg_left (rpow_y_sub_div_le hp) hC)

/-! ## Case `n ≠ 0` (T3: factor `2 * (1 + 4 * xiL1 n)`) -/

theorem modeLiftFactor_of_ne_zero {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    modeLiftFactor n = 2 * (1 + 4 * xiL1 n) := by
  simp [modeLiftFactor, hn]

theorem two_le_modeLiftFactor_of_ne_zero {n : Fin 3 → ℤ} (hn : n ≠ 0) :
    2 ≤ modeLiftFactor n := by
  rw [modeLiftFactor_of_ne_zero hn]
  have hxi : 0 ≤ xiL1 n := xiL1_nonneg n
  linarith

theorem norm_embedModeProfile_le_two_mul (n : Fin 3 → ℤ) {w : ℝ → ModeState} {C : ℝ}
    (hw : ModeProfileRhoBound C w) {p : Point} (hp : p ∈ Q0box 0) :
    ‖embedModeProfile n w p‖ ≤ 2 * C := by
  unfold embedModeProfile
  rw [norm_flat_symm]
  have h0 : ‖w (p 3) 0‖ ≤ C := norm_profile_slot_le hw hp.2 0
  have h1 : ‖w (p 3) 1‖ ≤ C := norm_profile_slot_le hw hp.2 1
  have hc : ‖Real.cos (phase n p) • w (p 3) 0‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Real.cos (phase n p)| * ‖w (p 3) 0‖
        ≤ 1 * C := mul_le_mul (Real.abs_cos_le_one _) h0 (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hs : ‖Real.sin (phase n p) • w (p 3) 1‖ ≤ C := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Real.sin (phase n p)| * ‖w (p 3) 1‖
        ≤ 1 * C := mul_le_mul (Real.abs_sin_le_one _) h1 (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  calc ‖Real.cos (phase n p) • w (p 3) 0 + Real.sin (phase n p) • w (p 3) 1‖
      ≤ ‖Real.cos (phase n p) • w (p 3) 0‖ + ‖Real.sin (phase n p) • w (p 3) 1‖ :=
        norm_add_le _ _
    _ ≤ C + C := add_le_add hc hs
    _ = 2 * C := by ring

theorem four_term_split (c s c' s' : ℝ) (a b a' b' : Fin 24 → ℝ) :
    (c • a + s • b) - (c' • a' + s' • b') =
      (c • (a - a') + s • (b - b')) + ((c - c') • a' + (s - s') • b') := by
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem norm_four_term_le (φ φ' : ℝ) (a b a' b' : Fin 24 → ℝ) :
    ‖(Real.cos φ • a + Real.sin φ • b) - (Real.cos φ' • a' + Real.sin φ' • b')‖ ≤
      ‖a - a'‖ + ‖b - b'‖ + |φ - φ'| * ‖a'‖ + |φ - φ'| * ‖b'‖ := by
  rw [four_term_split]
  have h1 : ‖Real.cos φ • (a - a')‖ ≤ ‖a - a'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Real.cos φ| * ‖a - a'‖
        ≤ 1 * ‖a - a'‖ := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (norm_nonneg _)
      _ = ‖a - a'‖ := one_mul _
  have h2 : ‖Real.sin φ • (b - b')‖ ≤ ‖b - b'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |Real.sin φ| * ‖b - b'‖
        ≤ 1 * ‖b - b'‖ := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one φ) (norm_nonneg _)
      _ = ‖b - b'‖ := one_mul _
  have h3 : ‖(Real.cos φ - Real.cos φ') • a'‖ ≤ |φ - φ'| * ‖a'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le φ φ') (norm_nonneg _)
  have h4 : ‖(Real.sin φ - Real.sin φ') • b'‖ ≤ |φ - φ'| * ‖b'‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_sin_sub_sin_le φ φ') (norm_nonneg _)
  have h12 : ‖Real.cos φ • (a - a') + Real.sin φ • (b - b')‖ ≤ ‖a - a'‖ + ‖b - b'‖ :=
    (norm_add_le _ _).trans (add_le_add h1 h2)
  have h34 : ‖(Real.cos φ - Real.cos φ') • a' + (Real.sin φ - Real.sin φ') • b'‖ ≤
      |φ - φ'| * ‖a'‖ + |φ - φ'| * ‖b'‖ :=
    (norm_add_le _ _).trans (add_le_add h3 h4)
  calc ‖(Real.cos φ • (a - a') + Real.sin φ • (b - b')) +
          ((Real.cos φ - Real.cos φ') • a' + (Real.sin φ - Real.sin φ') • b')‖
      ≤ (‖a - a'‖ + ‖b - b'‖) + (|φ - φ'| * ‖a'‖ + |φ - φ'| * ‖b'‖) :=
        (norm_add_le _ _).trans (add_le_add h12 h34)
    _ = ‖a - a'‖ + ‖b - b'‖ + |φ - φ'| * ‖a'‖ + |φ - φ'| * ‖b'‖ := by ring

theorem mode_lift_rhoBound_nonzero {n : Fin 3 → ℤ} (hn : n ≠ 0) (w : ℝ → ModeState)
    (C : ℝ) (hC : 0 ≤ C) (hw : ModeProfileRhoBound C w) :
    KWFprime255.RhoBound (modeLiftFactor n * C) (embedModeProfile n w) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hd => ?_⟩
  · exact (norm_embedModeProfile_le_two_mul n hw hp).trans
      (mul_le_mul_of_nonneg_right (two_le_modeLiftFactor_of_ne_zero hn) hC)
  · rw [modeLiftFactor_of_ne_zero hn]
    unfold embedModeProfile
    rw [flat_symm_sub, norm_flat_symm]
    have hy : |p 3 - q 3| ≤ p 3 / 2 := abs_y_sub_le_half hd
    have h_a_sub : ‖w (p 3) 0 - w (q 3) 0‖ ≤ C * (dist p q / p 3) ^ (1 / 3 : ℝ) :=
      (norm_profile_slot_sub_le hw hp.2 hq.2 hy 0).trans
        (mul_le_mul_of_nonneg_left (rpow_y_sub_div_le hp) hC)
    have h_b_sub : ‖w (p 3) 1 - w (q 3) 1‖ ≤ C * (dist p q / p 3) ^ (1 / 3 : ℝ) :=
      (norm_profile_slot_sub_le hw hp.2 hq.2 hy 1).trans
        (mul_le_mul_of_nonneg_left (rpow_y_sub_div_le hp) hC)
    have h_a' : ‖w (q 3) 0‖ ≤ C := norm_profile_slot_le hw hq.2 0
    have h_b' : ‖w (q 3) 1‖ ≤ C := norm_profile_slot_le hw hq.2 1
    have h_phi : |phase n p - phase n q| ≤ xiL1 n * dist p q := abs_phase_sub_le n p q
    have h_dist : dist p q ≤ 4 * (dist p q / p 3) ^ (1 / 3 : ℝ) := dist_le_four_mul_rpow hp hd
    have h_phi_rpow : |phase n p - phase n q| ≤
        xiL1 n * (4 * (dist p q / p 3) ^ (1 / 3 : ℝ)) :=
      h_phi.trans (mul_le_mul_of_nonneg_left h_dist (xiL1_nonneg n))
    have h_term3 : |phase n p - phase n q| * ‖w (q 3) 0‖ ≤
        (xiL1 n * (4 * (dist p q / p 3) ^ (1 / 3 : ℝ))) * C :=
      mul_le_mul h_phi_rpow h_a' (norm_nonneg _) ((abs_nonneg _).trans h_phi_rpow)
    have h_term4 : |phase n p - phase n q| * ‖w (q 3) 1‖ ≤
        (xiL1 n * (4 * (dist p q / p 3) ^ (1 / 3 : ℝ))) * C :=
      mul_le_mul h_phi_rpow h_b' (norm_nonneg _) ((abs_nonneg _).trans h_phi_rpow)
    have h4 := norm_four_term_le (phase n p) (phase n q) (w (p 3) 0) (w (p 3) 1)
      (w (q 3) 0) (w (q 3) 1)
    calc ‖(Real.cos (phase n p) • w (p 3) 0 + Real.sin (phase n p) • w (p 3) 1) -
            (Real.cos (phase n q) • w (q 3) 0 + Real.sin (phase n q) • w (q 3) 1)‖
        ≤ ‖w (p 3) 0 - w (q 3) 0‖ + ‖w (p 3) 1 - w (q 3) 1‖ +
            |phase n p - phase n q| * ‖w (q 3) 0‖ +
            |phase n p - phase n q| * ‖w (q 3) 1‖ := h4
      _ ≤ C * (dist p q / p 3) ^ (1 / 3 : ℝ) +
            C * (dist p q / p 3) ^ (1 / 3 : ℝ) +
            (xiL1 n * (4 * (dist p q / p 3) ^ (1 / 3 : ℝ))) * C +
            (xiL1 n * (4 * (dist p q / p 3) ^ (1 / 3 : ℝ))) * C := by
          linarith
      _ = 2 * (1 + 4 * xiL1 n) * C * (dist p q / p 3) ^ (1 / 3 : ℝ) := by ring

/-! ## Main Theorem (literal 784 statement) -/

theorem mode_lift_rhoBound (n : Fin 3 → ℤ) (w : ℝ → ModeState) (C : ℝ) (hC : 0 ≤ C)
    (hw : ModeProfileRhoBound C w) :
    KWFprime255.RhoBound (modeLiftFactor n * C) (embedModeProfile n w) := by
  by_cases hn : n = 0
  · subst hn
    exact mode_lift_rhoBound_zero w C hC hw
  · exact mode_lift_rhoBound_nonzero hn w C hC hw

end MWLitSpModeLiftRhoBoundLean790
