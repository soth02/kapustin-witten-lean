import MWLitSpModeContract784
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals
/-! Job mwlit-m3lean-797-120edf (MW-LIT-D23-SPMODE-M3-MODE-CONT-HALFLINE-LEAN-797-Lean).
Lean twin of the corrected Written M3 (795, review R1): kernel row sums, slotwise kernel bounds,
integrability on Ioc/Ioi, and the uniqueness half of `halfLine_existsUnique` at the literal 784
definitions. Internal sufficient constant 7/3 per side (q = 14/3 e^{-T} ‖H‖ < 14/60), not 11/3. -/
noncomputable section
namespace MWLitSpModeHalfLineLean797
open Set Filter MeasureTheory
open scoped Topology Matrix
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 MWLitSpModeContract784

/-! ## 1. Exact rational row sums (795 Lemma 2; review R2: 4/3, 1, 4/3, 1) -/

set_option maxRecDepth 100000 in
theorem rowsum_E1 : ∀ i : Fin 24, ∑ j : Fin 24, |E1coord i j| ≤ 4 / 3 := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsum_E2 : ∀ i : Fin 24, ∑ j : Fin 24, |E2coord i j| ≤ 1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsum_Em1 : ∀ i : Fin 24, ∑ j : Fin 24, |Em1coord i j| ≤ 4 / 3 := by decide +kernel
set_option maxRecDepth 100000 in
theorem rowsum_Em2 : ∀ i : Fin 24, ∑ j : Fin 24, |Em2coord i j| ≤ 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- sharpness: each bound is attained by some row (exact row-sum norm, not a majorant). -/
theorem rowsum_attained :
    (∃ i : Fin 24, ∑ j : Fin 24, |E1coord i j| = 4 / 3) ∧
    (∃ i : Fin 24, ∑ j : Fin 24, |E2coord i j| = 1) ∧
    (∃ i : Fin 24, ∑ j : Fin 24, |Em1coord i j| = 4 / 3) ∧
    (∃ i : Fin 24, ∑ j : Fin 24, |Em2coord i j| = 1) := by decide +kernel

/-! ## 2. Row-sum operator bound for `slotMat` on the Pi sup norm (795 Lemma 1) -/

theorem norm_mulVec_le (B : Matrix (Fin 24) (Fin 24) ℝ) (c : ℝ) (hc : ∀ i, ∑ j, |B i j| ≤ c)
    (v : Fin 24 → ℝ) : ‖B *ᵥ v‖ ≤ c * ‖v‖ := by
  have hc0 : 0 ≤ c := le_trans (Finset.sum_nonneg (fun j _ => abs_nonneg (B 0 j))) (hc 0)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc0 (norm_nonneg v))).2 (fun i => ?_)
  rw [Real.norm_eq_abs]
  change |∑ j, B i j * v j| ≤ c * ‖v‖
  calc |∑ j, B i j * v j| ≤ ∑ j, |B i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B i j| * ‖v‖ := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _))
    _ = (∑ j, |B i j|) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right (hc i) (norm_nonneg v)

theorem slotMat_apply (B : Matrix (Fin 24) (Fin 24) ℝ) (v : ModeState) (s : Fin 2) :
    slotMat B v s = B *ᵥ v s := by
  rfl

theorem norm_slotMat_le (B : Matrix (Fin 24) (Fin 24) ℝ) (c : ℝ) (hc : ∀ i, ∑ j, |B i j| ≤ c)
    (v : ModeState) : ‖slotMat B v‖ ≤ c * ‖v‖ := by
  have hc0 : 0 ≤ c := le_trans (Finset.sum_nonneg (fun j _ => abs_nonneg (B 0 j))) (hc 0)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hc0 (norm_nonneg v))).2 (fun s => ?_)
  rw [slotMat_apply]
  exact (norm_mulVec_le B c hc (v s)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v s) hc0)

theorem rowsum_cast (P : Matrix (Fin 24) (Fin 24) ℚ) (p : ℚ) (hP : ∀ i, ∑ j, |P i j| ≤ p) :
    ∀ i, ∑ j, |cast24 P i j| ≤ (p : ℝ) := by
  intro i
  have h := hP i
  simp only [cast24, Matrix.map_apply]
  exact_mod_cast h

theorem norm_E1_le (v : ModeState) : ‖slotMat (cast24 E1coord) v‖ ≤ 4 / 3 * ‖v‖ := by
  have h := norm_slotMat_le _ _ (rowsum_cast E1coord (4 / 3) rowsum_E1) v
  have hc : ((4 / 3 : ℚ) : ℝ) = 4 / 3 := by norm_num
  rwa [hc] at h

theorem norm_E2_le (v : ModeState) : ‖slotMat (cast24 E2coord) v‖ ≤ 1 * ‖v‖ := by
  have h := norm_slotMat_le _ _ (rowsum_cast E2coord 1 rowsum_E2) v
  have hc : ((1 : ℚ) : ℝ) = 1 := by norm_num
  rwa [hc] at h

theorem norm_Em1_le (v : ModeState) : ‖slotMat (cast24 Em1coord) v‖ ≤ 4 / 3 * ‖v‖ := by
  have h := norm_slotMat_le _ _ (rowsum_cast Em1coord (4 / 3) rowsum_Em1) v
  have hc : ((4 / 3 : ℚ) : ℝ) = 4 / 3 := by norm_num
  rwa [hc] at h

theorem norm_Em2_le (v : ModeState) : ‖slotMat (cast24 Em2coord) v‖ ≤ 1 * ‖v‖ := by
  have h := norm_slotMat_le _ _ (rowsum_cast Em2coord 1 rowsum_Em2) v
  have hc : ((1 : ℚ) : ℝ) = 1 := by norm_num
  rwa [hc] at h

/-! ## 3. Kernel factorization and pointwise kernel bounds (795 Lemma 3, constant 7/3) -/

theorem slotMat_comb (α β : ℝ) (P Q : Matrix (Fin 24) (Fin 24) ℝ) (v : ModeState) :
    slotMat (α • P + β • Q) v = α • slotMat P v + β • slotMat Q v := by
  funext s
  simp only [slotMat_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_mulVec,
    Matrix.smul_mulVec_assoc]

theorem kPlus_apply (τ : ℝ) (v : ModeState) : slotMat (expNegAPlus τ) v =
    Real.exp (-τ) • slotMat (cast24 E1coord) v + Real.exp (-2 * τ) • slotMat (cast24 E2coord) v :=
  slotMat_comb _ _ _ _ v

theorem kMinus_apply (τ : ℝ) (v : ModeState) : slotMat (expNegAMinus τ) v =
    Real.exp τ • slotMat (cast24 Em1coord) v + Real.exp (2 * τ) • slotMat (cast24 Em2coord) v :=
  slotMat_comb _ _ _ _ v

theorem norm_kPlus_le (τ : ℝ) (hτ : 0 ≤ τ) (v : ModeState) :
    ‖slotMat (expNegAPlus τ) v‖ ≤ 7 / 3 * Real.exp (-τ) * ‖v‖ := by
  rw [kPlus_apply]
  have h1 := norm_E1_le v
  have h2 := norm_E2_le v
  have he : Real.exp (-2 * τ) ≤ Real.exp (-τ) := Real.exp_le_exp.2 (by linarith)
  have hp1 := Real.exp_pos (-τ)
  have hp2 := Real.exp_pos (-2 * τ)
  calc ‖Real.exp (-τ) • slotMat (cast24 E1coord) v + Real.exp (-2 * τ) • slotMat (cast24 E2coord) v‖
      ≤ Real.exp (-τ) * ‖slotMat (cast24 E1coord) v‖
          + Real.exp (-2 * τ) * ‖slotMat (cast24 E2coord) v‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp1,
          abs_of_pos hp2]
    _ ≤ Real.exp (-τ) * (4 / 3 * ‖v‖) + Real.exp (-τ) * (1 * ‖v‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hp1.le) (mul_le_mul he h2 (norm_nonneg _) hp1.le)
    _ = 7 / 3 * Real.exp (-τ) * ‖v‖ := by ring

theorem norm_kMinus_le (τ : ℝ) (hτ : τ ≤ 0) (v : ModeState) :
    ‖slotMat (expNegAMinus τ) v‖ ≤ 7 / 3 * Real.exp τ * ‖v‖ := by
  rw [kMinus_apply]
  have h1 := norm_Em1_le v
  have h2 := norm_Em2_le v
  have he : Real.exp (2 * τ) ≤ Real.exp τ := Real.exp_le_exp.2 (by linarith)
  have hp1 := Real.exp_pos τ
  have hp2 := Real.exp_pos (2 * τ)
  calc ‖Real.exp τ • slotMat (cast24 Em1coord) v + Real.exp (2 * τ) • slotMat (cast24 Em2coord) v‖
      ≤ Real.exp τ * ‖slotMat (cast24 Em1coord) v‖
          + Real.exp (2 * τ) * ‖slotMat (cast24 Em2coord) v‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp1,
          abs_of_pos hp2]
    _ ≤ Real.exp τ * (4 / 3 * ‖v‖) + Real.exp τ * (1 * ‖v‖) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hp1.le) (mul_le_mul he h2 (norm_nonneg _) hp1.le)
    _ = 7 / 3 * Real.exp τ * ‖v‖ := by ring

/-! ## 4. Scalar exponential integrals (R1: valid for every real T, negative T included) -/

theorem integral_Ioc_exp_le (T t : ℝ) (h : T ≤ t) : ∫ s in Ioc T t, Real.exp (s - t) ≤ 1 := by
  rw [← intervalIntegral.integral_of_le h]
  have hf : (fun s => Real.exp (s - t)) = fun s => Real.exp s * Real.exp (-t) := by
    funext s; rw [sub_eq_add_neg, Real.exp_add]
  rw [hf, intervalIntegral.integral_mul_const, integral_exp, sub_mul]
  have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h2 : 0 ≤ Real.exp T * Real.exp (-t) := by positivity
  linarith

theorem integrableOn_exp_sub (t : ℝ) : IntegrableOn (fun s => Real.exp (t - s)) (Ioi t) := by
  have h0 := exp_neg_integrableOn_Ioi t (b := 1) one_pos
  have h := Integrable.const_mul h0 (Real.exp t)
  refine IntegrableOn.congr_fun h (fun s _ => ?_) measurableSet_Ioi
  rw [← Real.exp_add]; congr 1; ring

theorem integral_exp_sub_Ioi (t : ℝ) : ∫ s in Ioi t, Real.exp (t - s) = 1 := by
  have hf : (fun s => Real.exp (t - s)) = fun s => Real.exp t * Real.exp (-s) := by
    funext s; rw [sub_eq_add_neg, Real.exp_add]
  rw [hf, integral_const_mul, integral_exp_neg_Ioi, ← Real.exp_add]; simp

/-! ## 5. The forcing of a bounded continuous candidate -/

theorem extendIci_of_mem (T : ℝ) (u : BoundedContinuousFunction (Ici T) ModeState) {t : ℝ}
    (ht : t ∈ Ici T) : extendIci T u t = u ⟨t, ht⟩ := dif_pos ht

theorem continuousOn_extendIci (T : ℝ) (u : BoundedContinuousFunction (Ici T) ModeState) :
    ContinuousOn (extendIci T u) (Ici T) := by
  rw [continuousOn_iff_continuous_restrict]
  have h : (Ici T).restrict (extendIci T u) = u := by
    funext x
    simp only [Set.restrict_apply, extendIci_of_mem T u x.2]
  rw [h]; exact u.continuous

theorem norm_extendIci_le (T : ℝ) (u : BoundedContinuousFunction (Ici T) ModeState) (t : ℝ) :
    ‖extendIci T u t‖ ≤ ‖u‖ := by
  unfold extendIci
  split_ifs with h
  · exact u.norm_coe_le_norm _
  · simp

theorem norm_extendIci_sub_le (T : ℝ) (u v : BoundedContinuousFunction (Ici T) ModeState)
    {s : ℝ} (hs : s ∈ Ici T) : ‖extendIci T u s - extendIci T v s‖ ≤ dist u v := by
  rw [extendIci_of_mem T u hs, extendIci_of_mem T v hs, ← dist_eq_norm]
  exact BoundedContinuousFunction.dist_coe_le_dist _

theorem continuousOn_halfLineRHS (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState)
    (hg : ContinuousOn g (Ici T)) (u : BoundedContinuousFunction (Ici T) ModeState) :
    ContinuousOn (halfLineRHS n g (extendIci T u)) (Ici T) := by
  have he : Continuous fun s : ℝ => Real.exp (-s) := by fun_prop
  have hH : ContinuousOn (fun s => Hmode n (extendIci T u s)) (Ici T) :=
    (Hmode n).continuous.comp_continuousOn (continuousOn_extendIci T u)
  exact ((he.continuousOn.smul hH).add hg).neg

theorem norm_halfLineRHS_le (n : Fin 3 → ℤ) (g w : ℝ → ModeState) {T s : ℝ} (hs : T ≤ s) :
    ‖halfLineRHS n g w s‖ ≤ Real.exp (-T) * (‖Hmode n‖ * ‖w s‖) + ‖g s‖ := by
  unfold halfLineRHS
  rw [norm_neg]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) ((Hmode n).le_opNorm _)
    (norm_nonneg _) (Real.exp_pos _).le

theorem norm_halfLineRHS_sub_le (n : Fin 3 → ℤ) (g w w' : ℝ → ModeState) {T s : ℝ} (hs : T ≤ s) :
    ‖halfLineRHS n g w s - halfLineRHS n g w' s‖
      ≤ Real.exp (-T) * (‖Hmode n‖ * ‖w s - w' s‖) := by
  have h : halfLineRHS n g w s - halfLineRHS n g w' s
      = -(Real.exp (-s) • Hmode n (w s - w' s)) := by
    simp only [halfLineRHS, map_sub, smul_sub]; abel
  rw [h, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) ((Hmode n).le_opNorm _)
    (norm_nonneg _) (Real.exp_pos _).le

/-! ## 6. Integrability of the two kernel integrands -/

theorem continuousOn_kPlus_int (t : ℝ) {F : ℝ → ModeState} {S : Set ℝ} (hF : ContinuousOn F S) :
    ContinuousOn (fun s => slotMat (expNegAPlus (t - s)) (F s)) S := by
  simp only [kPlus_apply]
  have h1 : Continuous fun s : ℝ => Real.exp (-(t - s)) := by fun_prop
  have h2 : Continuous fun s : ℝ => Real.exp (-2 * (t - s)) := by fun_prop
  exact (h1.continuousOn.smul ((slotMat (cast24 E1coord)).continuous.comp_continuousOn hF)).add
    (h2.continuousOn.smul ((slotMat (cast24 E2coord)).continuous.comp_continuousOn hF))

theorem continuousOn_kMinus_int (t : ℝ) {F : ℝ → ModeState} {S : Set ℝ} (hF : ContinuousOn F S) :
    ContinuousOn (fun s => slotMat (expNegAMinus (t - s)) (F s)) S := by
  simp only [kMinus_apply]
  have h1 : Continuous fun s : ℝ => Real.exp (t - s) := by fun_prop
  have h2 : Continuous fun s : ℝ => Real.exp (2 * (t - s)) := by fun_prop
  exact (h1.continuousOn.smul ((slotMat (cast24 Em1coord)).continuous.comp_continuousOn hF)).add
    (h2.continuousOn.smul ((slotMat (cast24 Em2coord)).continuous.comp_continuousOn hF))

theorem integrableOn_Ioc_of_continuousOn {E : Type*} [NormedAddCommGroup E] {F : ℝ → E} {T t : ℝ}
    (hF : ContinuousOn F (Ici T)) : IntegrableOn F (Ioc T t) :=
  IntegrableOn.mono_set ((hF.mono Icc_subset_Ici_self).integrableOn_Icc) Ioc_subset_Icc_self

theorem integrableOn_Ioi_of_bound {F : ℝ → ModeState} {t C : ℝ} (hF : ContinuousOn F (Ioi t))
    (hb : ∀ s ∈ Ioi t, ‖F s‖ ≤ C * Real.exp (t - s)) : IntegrableOn F (Ioi t) := by
  have hm : Integrable (fun s => C * Real.exp (t - s)) (volume.restrict (Ioi t)) :=
    Integrable.const_mul (integrableOn_exp_sub t) C
  exact Integrable.mono' hm (hF.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi hb)

theorem integrableOn_kMinus {F : ℝ → ModeState} {T t M : ℝ} (ht : T ≤ t)
    (hF : ContinuousOn F (Ici T)) (hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ M) :
    IntegrableOn (fun s => slotMat (expNegAMinus (t - s)) (F s)) (Ioi t) := by
  have hsub : Ioi t ⊆ Ici T := fun s hs => le_trans ht (le_of_lt hs)
  refine integrableOn_Ioi_of_bound (C := 7 / 3 * M) ((continuousOn_kMinus_int t hF).mono hsub)
    (fun s hs => ?_)
  have hs' : t - s ≤ 0 := by linarith [mem_Ioi.1 hs]
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hFb s (hsub hs))
  calc ‖slotMat (expNegAMinus (t - s)) (F s)‖ ≤ 7 / 3 * Real.exp (t - s) * ‖F s‖ :=
        norm_kMinus_le _ hs' _
    _ ≤ 7 / 3 * Real.exp (t - s) * M :=
        mul_le_mul_of_nonneg_left (hFb s (hsub hs)) (by positivity)
    _ = 7 / 3 * M * Real.exp (t - s) := by ring

/-! ## 7. Difference estimates (795 Lemma 5 with the R1 replacements) -/

theorem norm_diff_Ioc_le {F G : ℝ → ModeState} {T t D : ℝ} (ht : T ≤ t) (hD : 0 ≤ D)
    (hF : ContinuousOn F (Ici T)) (hG : ContinuousOn G (Ici T))
    (hFG : ∀ s ∈ Ici T, ‖F s - G s‖ ≤ D) :
    ‖(∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (F s))
      - ∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (G s)‖ ≤ 7 / 3 * D := by
  have hiF : IntegrableOn (fun s => slotMat (expNegAPlus (t - s)) (F s)) (Ioc T t) :=
    integrableOn_Ioc_of_continuousOn (continuousOn_kPlus_int t hF)
  have hiG : IntegrableOn (fun s => slotMat (expNegAPlus (t - s)) (G s)) (Ioc T t) :=
    integrableOn_Ioc_of_continuousOn (continuousOn_kPlus_int t hG)
  have hmc : Continuous fun s : ℝ => 7 / 3 * D * Real.exp (s - t) := by fun_prop
  have hmaj : IntegrableOn (fun s => 7 / 3 * D * Real.exp (s - t)) (Ioc T t) :=
    integrableOn_Ioc_of_continuousOn hmc.continuousOn
  rw [← integral_sub hiF hiG]
  refine (norm_integral_le_of_norm_le hmaj
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_))).trans ?_
  · show ‖slotMat (expNegAPlus (t - s)) (F s) - slotMat (expNegAPlus (t - s)) (G s)‖
      ≤ 7 / 3 * D * Real.exp (s - t)
    rw [← map_sub]
    have hs1 : T ≤ s := le_of_lt hs.1
    have hs2 : 0 ≤ t - s := by linarith [hs.2]
    calc ‖slotMat (expNegAPlus (t - s)) (F s - G s)‖
        ≤ 7 / 3 * Real.exp (-(t - s)) * ‖F s - G s‖ := norm_kPlus_le _ hs2 _
      _ ≤ 7 / 3 * Real.exp (-(t - s)) * D :=
          mul_le_mul_of_nonneg_left (hFG s hs1) (by positivity)
      _ = 7 / 3 * D * Real.exp (s - t) := by rw [neg_sub]; ring
  · rw [integral_const_mul]
    have h1 := integral_Ioc_exp_le T t ht
    have hD0 : 0 ≤ 7 / 3 * D := by positivity
    calc 7 / 3 * D * ∫ s in Ioc T t, Real.exp (s - t) ≤ 7 / 3 * D * 1 :=
          mul_le_mul_of_nonneg_left h1 hD0
      _ = 7 / 3 * D := mul_one _

theorem norm_diff_Ioi_le {F G : ℝ → ModeState} {T t D M : ℝ} (ht : T ≤ t) (hD : 0 ≤ D)
    (hF : ContinuousOn F (Ici T)) (hG : ContinuousOn G (Ici T))
    (hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ M) (hGb : ∀ s ∈ Ici T, ‖G s‖ ≤ M)
    (hFG : ∀ s ∈ Ici T, ‖F s - G s‖ ≤ D) :
    ‖(∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (F s))
      - ∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (G s)‖ ≤ 7 / 3 * D := by
  have hiF := integrableOn_kMinus ht hF hFb
  have hiG := integrableOn_kMinus ht hG hGb
  have hmaj : IntegrableOn (fun s => 7 / 3 * D * Real.exp (t - s)) (Ioi t) :=
    Integrable.const_mul (integrableOn_exp_sub t) (7 / 3 * D)
  have hsub : Ioi t ⊆ Ici T := fun s hs => le_trans ht (le_of_lt hs)
  rw [← integral_sub hiF hiG]
  refine (norm_integral_le_of_norm_le hmaj
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_))).trans ?_
  · show ‖slotMat (expNegAMinus (t - s)) (F s) - slotMat (expNegAMinus (t - s)) (G s)‖
      ≤ 7 / 3 * D * Real.exp (t - s)
    rw [← map_sub]
    have hs2 : t - s ≤ 0 := by linarith [mem_Ioi.1 hs]
    calc ‖slotMat (expNegAMinus (t - s)) (F s - G s)‖
        ≤ 7 / 3 * Real.exp (t - s) * ‖F s - G s‖ := norm_kMinus_le _ hs2 _
      _ ≤ 7 / 3 * Real.exp (t - s) * D :=
          mul_le_mul_of_nonneg_left (hFG s (hsub hs)) (by positivity)
      _ = 7 / 3 * D * Real.exp (t - s) := by ring
  · rw [integral_const_mul, integral_exp_sub_Ioi, mul_one]

theorem norm_sub_sub_le (x I1 I2 J1 J2 : ModeState) {r1 r2 : ℝ} (h1 : ‖I1 - J1‖ ≤ r1)
    (h2 : ‖I2 - J2‖ ≤ r2) : ‖(x + I1 - I2) - (x + J1 - J2)‖ ≤ r1 + r2 := by
  have h : (x + I1 - I2) - (x + J1 - J2) = (I1 - J1) - (I2 - J2) := by abel
  rw [h]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- contraction constant of the corrected route: q = 14/3 e^{-T} ‖H‖ < 14/60 under `hSmall`. -/
theorem q_lt (n : Fin 3 → ℤ) (T : ℝ) (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ)) :
    14 / 3 * (Real.exp (-T) * ‖Hmode n‖) < 14 / 60 := by
  rw [mul_assoc] at hSmall; linarith

/-! ## 8. Uniqueness half of `halfLine_existsUnique` (hT, hga, ha unused: review A1) -/

theorem halfLine_unique (n : Fin 3 → ℤ) (T : ℝ)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (g : ℝ → ModeState) (hg : ContinuousOn g (Ici T))
    (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B) (a : ModeState)
    (u v : BoundedContinuousFunction (Ici T) ModeState)
    (hu : IsHalfLineSolution n T g (extendIci T u) a)
    (hv : IsHalfLineSolution n T g (extendIci T v) a) : u = v := by
  obtain ⟨B, hB⟩ := hgb
  set c : ℝ := Real.exp (-T) * ‖Hmode n‖ with hc
  set d : ℝ := dist u v with hd
  have hc0 : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hd0 : 0 ≤ d := dist_nonneg
  have hq := q_lt n T hSmall
  have hcd : 0 ≤ c * d := mul_nonneg hc0 hd0
  have hFu := continuousOn_halfLineRHS n T g hg u
  have hFv := continuousOn_halfLineRHS n T g hg v
  set M : ℝ := Real.exp (-T) * (‖Hmode n‖ * max ‖u‖ ‖v‖) + B with hM
  have hbd : ∀ w : BoundedContinuousFunction (Ici T) ModeState, ‖w‖ ≤ max ‖u‖ ‖v‖ →
      ∀ s ∈ Ici T, ‖halfLineRHS n g (extendIci T w) s‖ ≤ M := by
    intro w hw s hs
    refine (norm_halfLineRHS_le n g _ (mem_Ici.1 hs)).trans (add_le_add ?_ (hB s hs))
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left ((norm_extendIci_le T w s).trans hw) (norm_nonneg _)
  have hFub := hbd u (le_max_left _ _)
  have hFvb := hbd v (le_max_right _ _)
  have hFG : ∀ s ∈ Ici T, ‖halfLineRHS n g (extendIci T u) s - halfLineRHS n g (extendIci T v) s‖
      ≤ c * d := by
    intro s hs
    refine (norm_halfLineRHS_sub_le n g _ _ (mem_Ici.1 hs)).trans ?_
    rw [hc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (norm_extendIci_sub_le T u v hs) (norm_nonneg _)
  have key : ∀ x : Ici T, dist (u x) (v x) ≤ 14 / 3 * (c * d) := by
    rintro ⟨t, ht⟩
    have hut := hu t ht
    have hvt := hv t ht
    rw [extendIci_of_mem T u ht] at hut
    rw [extendIci_of_mem T v ht] at hvt
    rw [dist_eq_norm, hut, hvt]
    have h1 := norm_diff_Ioc_le (mem_Ici.1 ht) hcd hFu hFv hFG
    have h2 := norm_diff_Ioi_le (mem_Ici.1 ht) hcd hFu hFv hFub hFvb hFG
    refine (norm_sub_sub_le _ _ _ _ _ h1 h2).trans (le_of_eq ?_)
    ring
  have hle : d ≤ 14 / 3 * (c * d) :=
    (BoundedContinuousFunction.dist_le (by positivity)).2 key
  have hd' : d ≤ 0 := by nlinarith
  exact dist_le_zero.1 hd'

/-! ## 9. Controls -/

theorem Kmat_zero : Kmat 0 = 0 := by
  simp [Kmat, xi]

theorem Hmode_zero_apply (v : ModeState) : Hmode 0 v = 0 := by
  funext s i
  fin_cases s <;> simp [Hmode, Kmat_zero, Matrix.toLin'_apply]

/-- T4 member (784 CONTRACT M3 discriminator): at n = 0, g = 0 the free decaying flow
`t ↦ e^{-A₊(t-T)} a` solves the literal integral equation. -/
theorem member_control (T : ℝ) (a : ModeState) :
    IsHalfLineSolution 0 T 0 (fun t => slotMat (expNegAPlus (t - T)) a) a := by
  intro t _
  have h0 : ∀ (u : ℝ → ModeState) (s : ℝ), halfLineRHS 0 0 u s = 0 := by
    intro u s; simp [halfLineRHS, Hmode_zero_apply]
  simp [h0]

/-- T3: T = -log (7/2) is an allowed negative starting time (review R1 counterexample data). -/
theorem negT_allowed : -Real.log 4 < -Real.log (7 / 2) ∧ -Real.log (7 / 2) < 0 := by
  constructor
  · have := Real.log_lt_log (by norm_num : (0 : ℝ) < 7 / 2) (by norm_num : (7 / 2 : ℝ) < 4)
    linarith
  · have := Real.log_pos (by norm_num : (1 : ℝ) < 7 / 2)
    linarith

/-- T3 instance: uniqueness at the negative T = -log(7/2), n = 0, zero forcing. -/
theorem unique_negT (a : ModeState)
    (u v : BoundedContinuousFunction (Ici (-Real.log (7 / 2))) ModeState)
    (hu : IsHalfLineSolution 0 (-Real.log (7 / 2)) 0 (extendIci _ u) a)
    (hv : IsHalfLineSolution 0 (-Real.log (7 / 2)) 0 (extendIci _ v) a) : u = v := by
  have hH : Hmode 0 = 0 := ContinuousLinearMap.ext Hmode_zero_apply
  refine halfLine_unique 0 _ (by rw [hH, norm_zero, mul_zero]; norm_num) 0
    continuousOn_const ⟨0, fun t _ => by simp⟩ a u v hu hv

end MWLitSpModeHalfLineLean797
