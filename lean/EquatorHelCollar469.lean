import EquatorSqueeze1448
import CollarShell1427
import QuarticProjections
import ProductCutoffDerivSplit1442

set_option autoImplicit false

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Input2EquatorHelCollar469

theorem equator_hel_of_collar {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F]
    (A : ℝ → F →L[ℝ] F) {K : ℝ} (hK : 0 ≤ K)
    (hAK : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ‖A b‖ ≤ K * Real.sqrt (1 - b ^ 2))
    (α : F →L[ℝ] F)
    (hα : ∀ x : F, α (α (α (α x))) - (5 : ℝ) • α (α x) + (4 : ℝ) • x = 0)
    (R : ℝ → F →L[ℝ] F) {δ KR : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hRc : ContinuousOn R (Set.Ioc (0 : ℝ) δ))
    (hRK : ∀ b ∈ Set.Ioc (0 : ℝ) δ, ‖R b‖ ≤ KR)
    (V V' : ℝ → F)
    (hVd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt V (V' b) b)
    (hcollar : ∀ b ∈ Set.Ioc (0 : ℝ) δ, V' b = (1 / b) • α (V b) + R b (V b))
    (hL2 : IntegrableOn (fun b => ‖V b‖ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    {L : ℝ} (hL : ∀ x, |deriv ψ x| ≤ L)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (nhds 0)) :
    Tendsto (fun n => ∫ t, ((((ε n)⁻¹ * deriv ψ (t / ε n)) : ℝ) : ℂ) *
      ⟪V t, A t (V t)⟫_ℂ) atTop (nhds 0) := by
  have sub : Set.Ioc (0 : ℝ) δ ⊆ Set.Ioo 0 1 :=
    fun b hb => ⟨hb.1, lt_of_le_of_lt hb.2 hδ1⟩
  have vc : ContinuousOn V (Set.Ioo (0 : ℝ) 1) :=
    fun b hb => (hVd b hb).continuousAt.continuousWithinAt
  have gc : ContinuousOn (fun b => R b (V b)) (Set.Ioc (0 : ℝ) δ) :=
    hRc.clm_apply (vc.mono sub)
  let E : ℝ := ∫ b in Set.Ioo (0 : ℝ) 1, ‖V b‖ ^ 2
  have E0 : 0 ≤ E := integral_nonneg (fun b => sq_nonneg _)
  have hM : ∀ a ∈ Set.Ioc (0 : ℝ) δ, (∫ s in a..δ, ‖V s‖ ^ 2) ≤ E := by
    intro a ha
    rw [intervalIntegral.integral_of_le ha.2]
    exact setIntegral_mono_set hL2 (Filter.Eventually.of_forall (fun b => sq_nonneg _))
      (Filter.Eventually.of_forall (fun b hb => ⟨lt_trans ha.1 hb.1, lt_of_le_of_lt hb.2 hδ1⟩))
  let C := max KR 0
  have C0 : 0 ≤ C := le_max_right _ _
  have gbound : ∀ b ∈ Set.Ioc (0 : ℝ) δ, ‖R b (V b)‖ ^ 2 ≤ C ^ 2 * ‖V b‖ ^ 2 := by
    intro b hb
    have h : ‖R b (V b)‖ ≤ C * ‖V b‖ :=
      (R b).le_opNorm (V b) |>.trans (mul_le_mul_of_nonneg_right ((hRK b hb).trans (le_max_left _ _)) (norm_nonneg _))
    calc
      _ ≤ (C * ‖V b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := mul_pow _ _ _
  have hGb : ∀ a ∈ Set.Ioc (0 : ℝ) δ,
      (∫ s in a..δ, ‖R s (V s)‖ ^ 2) ≤ (Real.sqrt (C ^ 2 * E)) ^ 2 := by
    intro a ha
    have ss : Set.Icc a δ ⊆ Set.Ioc (0 : ℝ) δ :=
      fun b hb => ⟨lt_of_lt_of_le ha.1 hb.1, hb.2⟩
    have gi : IntervalIntegrable (fun s => ‖R s (V s)‖ ^ 2) volume a δ :=
      (show ContinuousOn (fun s => ‖R s (V s)‖ ^ 2) (Set.uIcc a δ) by
        simpa only [Set.uIcc_of_le ha.2] using (gc.mono ss).norm.pow 2).intervalIntegrable
    have vi : IntervalIntegrable (fun s => C ^ 2 * ‖V s‖ ^ 2) volume a δ :=
      (show ContinuousOn (fun s => C ^ 2 * ‖V s‖ ^ 2) (Set.uIcc a δ) by
        simpa only [Set.uIcc_of_le ha.2] using
          continuousOn_const.mul ((vc.mono (ss.trans sub)).norm.pow 2)).intervalIntegrable
    calc
      _ ≤ ∫ s in a..δ, C ^ 2 * ‖V s‖ ^ 2 :=
        intervalIntegral.integral_mono_on ha.2 gi vi (fun b hb => gbound b (ss hb))
      _ = C ^ 2 * (∫ s in a..δ, ‖V s‖ ^ 2) := intervalIntegral.integral_const_mul _ _
      _ ≤ C ^ 2 * E := mul_le_mul_of_nonneg_left (hM a ha) (sq_nonneg _)
      _ = _ := (Real.sq_sqrt (mul_nonneg (sq_nonneg C) E0)).symm
  obtain ⟨P, hP, _, hsum⟩ := Input2QuarticProjections400.quartic_spectral_projections α hα
  have hlam : ∀ i : Fin 4, (1 / 2 : ℝ) < (![2, 1, -1, -2] : Fin 4 → ℝ) i ∨
      (![2, 1, -1, -2] : Fin 4 → ℝ) i < -(1 / 2 : ℝ) := by
    intro i
    fin_cases i <;> norm_num
  have hv : ∀ b ∈ Set.Ioc (0 : ℝ) δ,
      HasDerivAt V ((1 / b) • α (V b) + R b (V b)) b := by
    intro b hb
    rw [← hcollar b hb]
    exact hVd b (sub hb)
  have hshell := (Input2CollarShell400.collar_shell_of_branches α P _ hP hsum hlam hδ
    (Real.sqrt_nonneg _) hv gc hGb hM).2.1
  apply Input2EquatorSqueeze434.equator_part_tendsto_zero A V
    (fun n t => (ε n)⁻¹ * deriv ψ (t / ε n)) ε hK vc hAK hε0 hεlim
    (L := L)
  · apply Filter.Eventually.of_forall
    intro n t ht
    have hd := Input2ProductCutoff428.deriv_vanish_off ψ hψ hψ0 hψ1
    have hz : deriv ψ (t / ε n) = 0 := by
      by_cases hlo : t ≤ ε n / 2
      · apply hd.1
        apply (div_le_iff₀ (hε0 n)).2
        nlinarith
      · apply hd.2
        apply (le_div_iff₀ (hε0 n)).2
        have : ε n ≤ t := le_of_not_gt (fun hh => ht ⟨lt_of_not_ge hlo, hh⟩)
        simpa using this
    rw [hz, mul_zero]
  · apply Filter.Eventually.of_forall
    intro n t
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hε0 n))]
    calc
      _ ≤ (ε n)⁻¹ * L := mul_le_mul_of_nonneg_left (hL _) (inv_nonneg.mpr (hε0 n).le)
      _ = L / ε n := by rw [div_eq_mul_inv, mul_comm]
  · exact hshell


end Input2EquatorHelCollar469
