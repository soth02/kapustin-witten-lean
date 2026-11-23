import MWLitSpModeHalfLineLean797
import Mathlib.Topology.MetricSpace.Contracting
set_option autoImplicit false
noncomputable section
namespace MWLitSpModeHalfLineExistence849
open Set Filter MeasureTheory
open scoped Topology
open MWLitSpModeContract784

/-! ## 1. Local slot-norm and forcing helpers from literal 784 definitions and bound 797 suppliers -/

theorem norm_E1_le (v : ModeState) : ‖slotMat (cast24 E1coord) v‖ ≤ 4 / 3 * ‖v‖ := by
  have h := MWLitSpModeHalfLineLean797.norm_slotMat_le _ _
    (MWLitSpModeHalfLineLean797.rowsum_cast E1coord (4 / 3) MWLitSpModeHalfLineLean797.rowsum_E1) v
  have hc : ((4 / 3 : ℚ) : ℝ) = 4 / 3 := by norm_num
  rwa [hc] at h

theorem norm_E2_le (v : ModeState) : ‖slotMat (cast24 E2coord) v‖ ≤ 1 * ‖v‖ := by
  have h := MWLitSpModeHalfLineLean797.norm_slotMat_le _ _
    (MWLitSpModeHalfLineLean797.rowsum_cast E2coord 1 MWLitSpModeHalfLineLean797.rowsum_E2) v
  have hc : ((1 : ℚ) : ℝ) = 1 := by norm_num
  rwa [hc] at h

theorem norm_Em1_le (v : ModeState) : ‖slotMat (cast24 Em1coord) v‖ ≤ 4 / 3 * ‖v‖ := by
  have h := MWLitSpModeHalfLineLean797.norm_slotMat_le _ _
    (MWLitSpModeHalfLineLean797.rowsum_cast Em1coord (4 / 3) MWLitSpModeHalfLineLean797.rowsum_Em1) v
  have hc : ((4 / 3 : ℚ) : ℝ) = 4 / 3 := by norm_num
  rwa [hc] at h

theorem norm_Em2_le (v : ModeState) : ‖slotMat (cast24 Em2coord) v‖ ≤ 1 * ‖v‖ := by
  have h := MWLitSpModeHalfLineLean797.norm_slotMat_le _ _
    (MWLitSpModeHalfLineLean797.rowsum_cast Em2coord 1 MWLitSpModeHalfLineLean797.rowsum_Em2) v
  have hc : ((1 : ℚ) : ℝ) = 1 := by norm_num
  rwa [hc] at h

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

theorem norm_sub_sub_le (x I1 I2 J1 J2 : ModeState) {r1 r2 : ℝ} (h1 : ‖I1 - J1‖ ≤ r1)
    (h2 : ‖I2 - J2‖ ≤ r2) : ‖(x + I1 - I2) - (x + J1 - J2)‖ ≤ r1 + r2 := by
  have h : (x + I1 - I2) - (x + J1 - J2) = (I1 - J1) - (I2 - J2) := by abel
  rw [h]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-! ## 2. Moving-endpoint integral continuity on `Ici T` -/

theorem continuousOn_integral_Ioc {H : ℝ → ModeState} {T : ℝ} (hH : ContinuousOn H (Ici T)) :
    ContinuousOn (fun t => ∫ s in Ioc T t, H s) (Ici T) := by
  intro t₀ ht₀
  have hsub : Icc T (t₀ + 1) ⊆ Ici T := Icc_subset_Ici_self
  have hint : IntegrableOn H (Icc T (t₀ + 1)) := (hH.mono hsub).integrableOn_Icc
  have hc : ContinuousOn (fun t => ∫ s in Ioc T t, H s) (Icc T (t₀ + 1)) :=
    intervalIntegral.continuousOn_primitive hint
  have ht₀_mem : t₀ ∈ Icc T (t₀ + 1) := ⟨ht₀, by linarith⟩
  have hcw : ContinuousWithinAt (fun t => ∫ s in Ioc T t, H s) (Icc T (t₀ + 1)) t₀ :=
    hc t₀ ht₀_mem
  unfold ContinuousWithinAt at hcw ⊢
  rwa [← Ici_inter_Iic, ← nhdsWithin_restrict' (Ici T) (Iic_mem_nhds (lt_add_one t₀))] at hcw

/-! ## 3. R1-corrected exponential primitive bounds and integral continuity -/

noncomputable def p1Int (F : ℝ → ModeState) (s : ℝ) : ModeState :=
  Real.exp s • slotMat (cast24 E1coord) (F s)

noncomputable def p2Int (F : ℝ → ModeState) (s : ℝ) : ModeState :=
  Real.exp (2 * s) • slotMat (cast24 E2coord) (F s)

noncomputable def q1Int (F : ℝ → ModeState) (s : ℝ) : ModeState :=
  Real.exp (-s) • slotMat (cast24 Em1coord) (F s)

noncomputable def q2Int (F : ℝ → ModeState) (s : ℝ) : ModeState :=
  Real.exp (-2 * s) • slotMat (cast24 Em2coord) (F s)

theorem norm_p1Int_le_of_Ioc {F : ℝ → ModeState} {T t M s : ℝ}
    (hFb : ∀ r ∈ Ici T, ‖F r‖ ≤ M) (hs : s ∈ Ioc T t) :
    ‖p1Int F s‖ ≤ 4 / 3 * (Real.exp t * M) := by
  unfold p1Int
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
  have hsT : s ∈ Ici T := le_of_lt hs.1
  have h1 : ‖slotMat (cast24 E1coord) (F s)‖ ≤ 4 / 3 * M :=
    (norm_E1_le (F s)).trans (mul_le_mul_of_nonneg_left (hFb s hsT) (by positivity))
  have he : Real.exp s ≤ Real.exp t := Real.exp_le_exp.2 hs.2
  calc Real.exp s * ‖slotMat (cast24 E1coord) (F s)‖
      ≤ Real.exp t * (4 / 3 * M) :=
        mul_le_mul he h1 (norm_nonneg _) (Real.exp_pos t).le
    _ = 4 / 3 * (Real.exp t * M) := by ring

theorem norm_p2Int_le_of_Ioc {F : ℝ → ModeState} {T t M s : ℝ}
    (hFb : ∀ r ∈ Ici T, ‖F r‖ ≤ M) (hs : s ∈ Ioc T t) :
    ‖p2Int F s‖ ≤ 1 * (Real.exp (2 * t) * M) := by
  unfold p2Int
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (2 * s))]
  have hsT : s ∈ Ici T := le_of_lt hs.1
  have h1 : ‖slotMat (cast24 E2coord) (F s)‖ ≤ 1 * M :=
    (norm_E2_le (F s)).trans (mul_le_mul_of_nonneg_left (hFb s hsT) (by positivity))
  have he : Real.exp (2 * s) ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith [hs.2])
  calc Real.exp (2 * s) * ‖slotMat (cast24 E2coord) (F s)‖
      ≤ Real.exp (2 * t) * (1 * M) :=
        mul_le_mul he h1 (norm_nonneg _) (Real.exp_pos (2 * t)).le
    _ = 1 * (Real.exp (2 * t) * M) := by ring

theorem exp_neg_two_mul_le_of_Ici {T s : ℝ} (hs : s ∈ Ici T) :
    Real.exp (-2 * s) ≤ Real.exp (-T) * Real.exp (-s) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [mem_Ici.1 hs])

theorem norm_q1Int_le_of_Ici {F : ℝ → ModeState} {T M s : ℝ}
    (hFb : ∀ r ∈ Ici T, ‖F r‖ ≤ M) (hs : s ∈ Ici T) :
    ‖q1Int F s‖ ≤ (4 / 3 * M) * Real.exp (-s) := by
  unfold q1Int
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-s))]
  have h1 : ‖slotMat (cast24 Em1coord) (F s)‖ ≤ 4 / 3 * M :=
    (norm_Em1_le (F s)).trans (mul_le_mul_of_nonneg_left (hFb s hs) (by positivity))
  calc Real.exp (-s) * ‖slotMat (cast24 Em1coord) (F s)‖
      ≤ Real.exp (-s) * (4 / 3 * M) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-s)).le
    _ = (4 / 3 * M) * Real.exp (-s) := by ring

theorem norm_q2Int_le_of_Ici {F : ℝ → ModeState} {T M s : ℝ}
    (hFb : ∀ r ∈ Ici T, ‖F r‖ ≤ M) (hs : s ∈ Ici T) :
    ‖q2Int F s‖ ≤ (1 * (Real.exp (-T) * M)) * Real.exp (-s) := by
  unfold q2Int
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-2 * s))]
  have h1 : ‖slotMat (cast24 Em2coord) (F s)‖ ≤ 1 * M :=
    (norm_Em2_le (F s)).trans (mul_le_mul_of_nonneg_left (hFb s hs) (by positivity))
  have he : Real.exp (-2 * s) ≤ Real.exp (-T) * Real.exp (-s) := exp_neg_two_mul_le_of_Ici hs
  have hpos : 0 ≤ Real.exp (-T) * Real.exp (-s) := by positivity
  calc Real.exp (-2 * s) * ‖slotMat (cast24 Em2coord) (F s)‖
      ≤ (Real.exp (-T) * Real.exp (-s)) * (1 * M) :=
        mul_le_mul he h1 (norm_nonneg _) hpos
    _ = (1 * (Real.exp (-T) * M)) * Real.exp (-s) := by ring

theorem continuousOn_p1Int {F : ℝ → ModeState} {T : ℝ} (hF : ContinuousOn F (Ici T)) :
    ContinuousOn (p1Int F) (Ici T) := by
  unfold p1Int
  have he : Continuous fun s : ℝ => Real.exp s := by fun_prop
  exact he.continuousOn.smul ((slotMat (cast24 E1coord)).continuous.comp_continuousOn hF)

theorem continuousOn_p2Int {F : ℝ → ModeState} {T : ℝ} (hF : ContinuousOn F (Ici T)) :
    ContinuousOn (p2Int F) (Ici T) := by
  unfold p2Int
  have he : Continuous fun s : ℝ => Real.exp (2 * s) := by fun_prop
  exact he.continuousOn.smul ((slotMat (cast24 E2coord)).continuous.comp_continuousOn hF)

theorem continuousOn_q1Int {F : ℝ → ModeState} {T : ℝ} (hF : ContinuousOn F (Ici T)) :
    ContinuousOn (q1Int F) (Ici T) := by
  unfold q1Int
  have he : Continuous fun s : ℝ => Real.exp (-s) := by fun_prop
  exact he.continuousOn.smul ((slotMat (cast24 Em1coord)).continuous.comp_continuousOn hF)

theorem continuousOn_q2Int {F : ℝ → ModeState} {T : ℝ} (hF : ContinuousOn F (Ici T)) :
    ContinuousOn (q2Int F) (Ici T) := by
  unfold q2Int
  have he : Continuous fun s : ℝ => Real.exp (-2 * s) := by fun_prop
  exact he.continuousOn.smul ((slotMat (cast24 Em2coord)).continuous.comp_continuousOn hF)

theorem integrableOn_exp_neg (T : ℝ) : IntegrableOn (fun s => Real.exp (-s)) (Ioi T) := by
  have h0 := exp_neg_integrableOn_Ioi T (b := 1) one_pos
  refine IntegrableOn.congr_fun h0 (fun s _ => ?_) measurableSet_Ioi
  simp

theorem integrableOn_q1Int_Ioi {F : ℝ → ModeState} {T M : ℝ}
    (hF : ContinuousOn F (Ici T)) (hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ M) :
    IntegrableOn (q1Int F) (Ioi T) := by
  have hm : Integrable (fun s => (4 / 3 * M) * Real.exp (-s)) (volume.restrict (Ioi T)) :=
    Integrable.const_mul (integrableOn_exp_neg T) (4 / 3 * M)
  refine Integrable.mono' hm
    (((continuousOn_q1Int hF).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_))
  exact norm_q1Int_le_of_Ici hFb (Ioi_subset_Ici_self hs)

theorem integrableOn_q2Int_Ioi {F : ℝ → ModeState} {T M : ℝ}
    (hF : ContinuousOn F (Ici T)) (hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ M) :
    IntegrableOn (q2Int F) (Ioi T) := by
  have hm : Integrable (fun s => (1 * (Real.exp (-T) * M)) * Real.exp (-s))
      (volume.restrict (Ioi T)) :=
    Integrable.const_mul (integrableOn_exp_neg T) (1 * (Real.exp (-T) * M))
  refine Integrable.mono' hm
    (((continuousOn_q2Int hF).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs => ?_))
  exact norm_q2Int_le_of_Ici hFb (Ioi_subset_Ici_self hs)

theorem kPlus_decomp (F : ℝ → ModeState) (t s : ℝ) :
    slotMat (expNegAPlus (t - s)) (F s) =
      Real.exp (-t) • p1Int F s + Real.exp (-2 * t) • p2Int F s := by
  rw [MWLitSpModeHalfLineLean797.kPlus_apply]
  unfold p1Int p2Int
  have h1 : Real.exp (-(t - s)) = Real.exp (-t) * Real.exp s := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-2 * (t - s)) = Real.exp (-2 * t) * Real.exp (2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, mul_smul, mul_smul]

theorem kMinus_decomp (F : ℝ → ModeState) (t s : ℝ) :
    slotMat (expNegAMinus (t - s)) (F s) =
      Real.exp t • q1Int F s + Real.exp (2 * t) • q2Int F s := by
  rw [MWLitSpModeHalfLineLean797.kMinus_apply]
  unfold q1Int q2Int
  have h1 : Real.exp (t - s) = Real.exp t * Real.exp (-s) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have h2 : Real.exp (2 * (t - s)) = Real.exp (2 * t) * Real.exp (-2 * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, mul_smul, mul_smul]

theorem integral_kPlus_eq {F : ℝ → ModeState} {T t : ℝ} (hF : ContinuousOn F (Ici T)) :
    ∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (F s) =
      Real.exp (-t) • (∫ s in Ioc T t, p1Int F s) +
        Real.exp (-2 * t) • (∫ s in Ioc T t, p2Int F s) := by
  have hp1 : IntegrableOn (p1Int F) (Ioc T t) :=
    MWLitSpModeHalfLineLean797.integrableOn_Ioc_of_continuousOn (continuousOn_p1Int hF)
  have hp2 : IntegrableOn (p2Int F) (Ioc T t) :=
    MWLitSpModeHalfLineLean797.integrableOn_Ioc_of_continuousOn (continuousOn_p2Int hF)
  have h1 : IntegrableOn (fun s => Real.exp (-t) • p1Int F s) (Ioc T t) := hp1.smul (Real.exp (-t))
  have h2 : IntegrableOn (fun s => Real.exp (-2 * t) • p2Int F s) (Ioc T t) :=
    hp2.smul (Real.exp (-2 * t))
  simp_rw [kPlus_decomp F t]
  rw [integral_add h1 h2, integral_smul, integral_smul]

theorem continuousOn_integral_kPlus {F : ℝ → ModeState} {T : ℝ} (hF : ContinuousOn F (Ici T)) :
    ContinuousOn (fun t => ∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (F s)) (Ici T) := by
  have h_eq : (fun t => ∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (F s)) =
      fun t => Real.exp (-t) • (∫ s in Ioc T t, p1Int F s) +
        Real.exp (-2 * t) • (∫ s in Ioc T t, p2Int F s) := by
    funext t; exact integral_kPlus_eq hF
  rw [h_eq]
  have he1 : Continuous fun t : ℝ => Real.exp (-t) := by fun_prop
  have he2 : Continuous fun t : ℝ => Real.exp (-2 * t) := by fun_prop
  have hc1 := continuousOn_integral_Ioc (continuousOn_p1Int hF)
  have hc2 := continuousOn_integral_Ioc (continuousOn_p2Int hF)
  exact (he1.continuousOn.smul hc1).add (he2.continuousOn.smul hc2)

theorem integral_Ioi_eq_sub {Q : ℝ → ModeState} {T t : ℝ} (ht : T ≤ t)
    (hQ : IntegrableOn Q (Ioi T)) :
    ∫ s in Ioi t, Q s = (∫ s in Ioi T, Q s) - (∫ s in Ioc T t, Q s) := by
  have hsub : Ioc T t ⊆ Ioi T := fun _ hx => hx.1
  have hdiff : Ioi T \ Ioc T t = Ioi t := by
    ext s
    simp only [mem_diff, mem_Ioi, mem_Ioc, not_and, not_le]
    exact ⟨fun h => h.2 h.1, fun h => ⟨lt_of_le_of_lt ht h, fun _ => h⟩⟩
  rw [← hdiff]
  exact integral_diff measurableSet_Ioc hQ hsub

theorem integral_kMinus_eq {F : ℝ → ModeState} {T t M : ℝ} (ht : T ≤ t)
    (hF : ContinuousOn F (Ici T)) (hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ M) :
    ∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (F s) =
      Real.exp t • ((∫ s in Ioi T, q1Int F s) - (∫ s in Ioc T t, q1Int F s)) +
        Real.exp (2 * t) • ((∫ s in Ioi T, q2Int F s) - (∫ s in Ioc T t, q2Int F s)) := by
  have hsub : Ioi t ⊆ Ioi T := fun _ hs => lt_of_le_of_lt ht hs
  have hq1T : IntegrableOn (q1Int F) (Ioi T) := integrableOn_q1Int_Ioi hF hFb
  have hq2T : IntegrableOn (q2Int F) (Ioi T) := integrableOn_q2Int_Ioi hF hFb
  have hq1 : IntegrableOn (q1Int F) (Ioi t) := hq1T.mono_set hsub
  have hq2 : IntegrableOn (q2Int F) (Ioi t) := hq2T.mono_set hsub
  have h1 : IntegrableOn (fun s => Real.exp t • q1Int F s) (Ioi t) := hq1.smul (Real.exp t)
  have h2 : IntegrableOn (fun s => Real.exp (2 * t) • q2Int F s) (Ioi t) :=
    hq2.smul (Real.exp (2 * t))
  simp_rw [kMinus_decomp F t]
  rw [integral_add h1 h2, integral_smul, integral_smul,
    integral_Ioi_eq_sub ht hq1T, integral_Ioi_eq_sub ht hq2T]

theorem continuousOn_integral_kMinus {F : ℝ → ModeState} {T M : ℝ}
    (hF : ContinuousOn F (Ici T)) (hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ M) :
    ContinuousOn (fun t => ∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (F s)) (Ici T) := by
  have he1 : Continuous fun t : ℝ => Real.exp t := by fun_prop
  have he2 : Continuous fun t : ℝ => Real.exp (2 * t) := by fun_prop
  have hc1 : ContinuousOn
      (fun t => (∫ s in Ioi T, q1Int F s) - (∫ s in Ioc T t, q1Int F s)) (Ici T) :=
    continuousOn_const.sub (continuousOn_integral_Ioc (continuousOn_q1Int hF))
  have hc2 : ContinuousOn
      (fun t => (∫ s in Ioi T, q2Int F s) - (∫ s in Ioc T t, q2Int F s)) (Ici T) :=
    continuousOn_const.sub (continuousOn_integral_Ioc (continuousOn_q2Int hF))
  have h_rhs : ContinuousOn
      (fun t => Real.exp t • ((∫ s in Ioi T, q1Int F s) - (∫ s in Ioc T t, q1Int F s)) +
        Real.exp (2 * t) • ((∫ s in Ioi T, q2Int F s) - (∫ s in Ioc T t, q2Int F s))) (Ici T) :=
    (he1.continuousOn.smul hc1).add (he2.continuousOn.smul hc2)
  exact h_rhs.congr (fun t ht => integral_kMinus_eq ht hF hFb)

/-! ## 4. Continuity and uniform boundedness of the fixed-point map on `Ici T` -/

noncomputable def phiRaw (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState) (a : ModeState)
    (u : BoundedContinuousFunction (Ici T) ModeState) (t : ℝ) : ModeState :=
  slotMat (expNegAPlus (t - T)) a
    + (∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (halfLineRHS n g (extendIci T u) s))
    - (∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (halfLineRHS n g (extendIci T u) s))

theorem continuousOn_freeTerm (T : ℝ) (a : ModeState) :
    ContinuousOn (fun t => slotMat (expNegAPlus (t - T)) a) (Ici T) := by
  simp only [MWLitSpModeHalfLineLean797.kPlus_apply]
  have h1 : Continuous fun t : ℝ => Real.exp (-(t - T)) := by fun_prop
  have h2 : Continuous fun t : ℝ => Real.exp (-2 * (t - T)) := by fun_prop
  exact (h1.continuousOn.smul continuousOn_const).add (h2.continuousOn.smul continuousOn_const)

theorem norm_freeTerm_le {T t : ℝ} (ht : T ≤ t) (a : ModeState) :
    ‖slotMat (expNegAPlus (t - T)) a‖ ≤ 7 / 3 * ‖a‖ := by
  have hτ : 0 ≤ t - T := sub_nonneg.2 ht
  have he : Real.exp (-(t - T)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by linarith)
  calc ‖slotMat (expNegAPlus (t - T)) a‖
      ≤ 7 / 3 * Real.exp (-(t - T)) * ‖a‖ := MWLitSpModeHalfLineLean797.norm_kPlus_le (t - T) hτ a
    _ ≤ 7 / 3 * 1 * ‖a‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
        exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = 7 / 3 * ‖a‖ := by ring

theorem norm_integral_kPlus_le {F : ℝ → ModeState} {T t M : ℝ} (ht : T ≤ t) (hM : 0 ≤ M)
    (hF : ContinuousOn F (Ici T)) (hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ M) :
    ‖∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (F s)‖ ≤ 7 / 3 * M := by
  have h := MWLitSpModeHalfLineLean797.norm_diff_Ioc_le (G := 0) ht hM hF continuousOn_const
    (fun s hs => by simpa using hFb s hs)
  simpa using h

theorem norm_integral_kMinus_le {F : ℝ → ModeState} {T t M : ℝ} (ht : T ≤ t) (hM : 0 ≤ M)
    (hF : ContinuousOn F (Ici T)) (hFb : ∀ s ∈ Ici T, ‖F s‖ ≤ M) :
    ‖∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (F s)‖ ≤ 7 / 3 * M := by
  have h := MWLitSpModeHalfLineLean797.norm_diff_Ioi_le (G := 0) ht hM hF continuousOn_const
    hFb (fun _ _ => by simp [hM]) (fun s hs => by simpa using hFb s hs)
  simpa using h

theorem norm_halfLineRHS_extendIci_le (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState)
    {B : ℝ} (hB : ∀ t ∈ Ici T, ‖g t‖ ≤ B) (u : BoundedContinuousFunction (Ici T) ModeState)
    {s : ℝ} (hs : s ∈ Ici T) :
    ‖halfLineRHS n g (extendIci T u) s‖ ≤
      Real.exp (-T) * (‖Hmode n‖ * ‖u‖) + max B 0 := by
  refine (norm_halfLineRHS_le n g (extendIci T u) (mem_Ici.1 hs)).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (norm_extendIci_le T u s) (norm_nonneg _)
  · exact (hB s hs).trans (le_max_left B 0)

theorem continuousOn_phiRaw (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState)
    (hg : ContinuousOn g (Ici T)) (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B)
    (a : ModeState) (u : BoundedContinuousFunction (Ici T) ModeState) :
    ContinuousOn (phiRaw n T g a u) (Ici T) := by
  obtain ⟨B, hB⟩ := hgb
  have hF := continuousOn_halfLineRHS n T g hg u
  have hFb : ∀ s ∈ Ici T, ‖halfLineRHS n g (extendIci T u) s‖ ≤
      Real.exp (-T) * (‖Hmode n‖ * ‖u‖) + max B 0 :=
    fun s hs => norm_halfLineRHS_extendIci_le n T g hB u hs
  exact ((continuousOn_freeTerm T a).add (continuousOn_integral_kPlus hF)).sub
    (continuousOn_integral_kMinus hF hFb)

theorem norm_phiRaw_le (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState)
    (hg : ContinuousOn g (Ici T)) {B : ℝ} (hB : ∀ t ∈ Ici T, ‖g t‖ ≤ B)
    (a : ModeState) (u : BoundedContinuousFunction (Ici T) ModeState)
    {t : ℝ} (ht : t ∈ Ici T) :
    ‖phiRaw n T g a u t‖ ≤
      7 / 3 * ‖a‖ + 14 / 3 * (Real.exp (-T) * (‖Hmode n‖ * ‖u‖) + max B 0) := by
  unfold phiRaw
  set M := Real.exp (-T) * (‖Hmode n‖ * ‖u‖) + max B 0
  have hM : 0 ≤ M := by positivity
  have hF := continuousOn_halfLineRHS n T g hg u
  have hFb : ∀ s ∈ Ici T, ‖halfLineRHS n g (extendIci T u) s‖ ≤ M :=
    fun s hs => norm_halfLineRHS_extendIci_le n T g hB u hs
  have h0 := norm_freeTerm_le (mem_Ici.1 ht) a
  have h1 := norm_integral_kPlus_le (mem_Ici.1 ht) hM hF hFb
  have h2 := norm_integral_kMinus_le (mem_Ici.1 ht) hM hF hFb
  calc ‖slotMat (expNegAPlus (t - T)) a
        + (∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (halfLineRHS n g (extendIci T u) s))
        - (∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (halfLineRHS n g (extendIci T u) s))‖
      ≤ ‖slotMat (expNegAPlus (t - T)) a
          + (∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (halfLineRHS n g (extendIci T u) s))‖
        + ‖∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (halfLineRHS n g (extendIci T u) s)‖ :=
        norm_sub_le _ _
    _ ≤ (‖slotMat (expNegAPlus (t - T)) a‖
          + ‖∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (halfLineRHS n g (extendIci T u) s)‖)
        + ‖∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (halfLineRHS n g (extendIci T u) s)‖ :=
        add_le_add_right (norm_add_le _ _) _
    _ ≤ (7 / 3 * ‖a‖ + 7 / 3 * M) + 7 / 3 * M := add_le_add (add_le_add h0 h1) h2
    _ = 7 / 3 * ‖a‖ + 14 / 3 * M := by ring

/-! ## 5. Contraction on `BoundedContinuousFunction (Ici T) ModeState` and fixed-point existence -/

noncomputable def phiMap (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState)
    (hg : ContinuousOn g (Ici T)) (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B)
    (a : ModeState) (u : BoundedContinuousFunction (Ici T) ModeState) :
    BoundedContinuousFunction (Ici T) ModeState :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici T => phiRaw n T g a u x.1)
    (continuousOn_iff_continuous_restrict.1 (continuousOn_phiRaw n T g hg hgb a u))
    (7 / 3 * ‖a‖ + 14 / 3 * (Real.exp (-T) * (‖Hmode n‖ * ‖u‖) + max (Classical.choose hgb) 0))
    (fun x => norm_phiRaw_le n T g hg (Classical.choose_spec hgb) a u x.2)

@[simp]
theorem phiMap_apply (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState)
    (hg : ContinuousOn g (Ici T)) (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B)
    (a : ModeState) (u : BoundedContinuousFunction (Ici T) ModeState) (x : Ici T) :
    phiMap n T g hg hgb a u x = phiRaw n T g a u x.1 := rfl

theorem dist_phiMap_le (n : Fin 3 → ℤ) (T : ℝ) (g : ℝ → ModeState)
    (hg : ContinuousOn g (Ici T)) (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B)
    (a : ModeState) (u v : BoundedContinuousFunction (Ici T) ModeState) :
    dist (phiMap n T g hg hgb a u) (phiMap n T g hg hgb a v) ≤
      (14 / 3 * (Real.exp (-T) * ‖Hmode n‖)) * dist u v := by
  obtain ⟨B, hB⟩ := hgb
  set c : ℝ := Real.exp (-T) * ‖Hmode n‖ with hc
  set d : ℝ := dist u v
  have hc0 : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hd0 : 0 ≤ d := dist_nonneg
  have hcd : 0 ≤ c * d := mul_nonneg hc0 hd0
  have hFu := continuousOn_halfLineRHS n T g hg u
  have hFv := continuousOn_halfLineRHS n T g hg v
  set M : ℝ := Real.exp (-T) * (‖Hmode n‖ * max ‖u‖ ‖v‖) + B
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
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 (fun x => ?_)
  rcases x with ⟨t, ht⟩
  rw [phiMap_apply, phiMap_apply, dist_eq_norm]
  unfold phiRaw
  have h1 := MWLitSpModeHalfLineLean797.norm_diff_Ioc_le (mem_Ici.1 ht) hcd hFu hFv hFG
  have h2 := MWLitSpModeHalfLineLean797.norm_diff_Ioi_le (mem_Ici.1 ht) hcd hFu hFv hFub hFvb hFG
  refine (norm_sub_sub_le _ _ _ _ _ h1 h2).trans (le_of_eq ?_)
  ring

noncomputable def contractK (n : Fin 3 → ℤ) (T : ℝ) : NNReal :=
  ⟨14 / 3 * (Real.exp (-T) * ‖Hmode n‖), by positivity⟩

theorem contractingWith_phiMap (n : Fin 3 → ℤ) (T : ℝ)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (g : ℝ → ModeState) (hg : ContinuousOn g (Ici T))
    (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B) (a : ModeState) :
    ContractingWith (contractK n T) (phiMap n T g hg hgb a) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul (fun u v => dist_phiMap_le n T g hg hgb a u v)⟩
  change (contractK n T : ℝ) < 1
  unfold contractK
  dsimp
  have hq := MWLitSpModeHalfLineLean797.q_lt n T hSmall
  linarith

theorem halfLine_exists (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (g : ℝ → ModeState) (hga : ModeAdmissible n g) (hg : ContinuousOn g (Ici T))
    (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B) (a : ModeState) (ha : a ∈ EPlusSpace n) :
    ∃ u : BoundedContinuousFunction (Ici T) ModeState,
      IsHalfLineSolution n T g (extendIci T u) a := by
  have _ : -Real.log 4 < T ∧ ModeAdmissible n g ∧ a ∈ EPlusSpace n := ⟨hT, hga, ha⟩
  have hcontr := contractingWith_phiMap n T hSmall g hg hgb a
  let u := ContractingWith.fixedPoint (phiMap n T g hg hgb a) hcontr
  have hu : phiMap n T g hg hgb a u = u := hcontr.fixedPoint_isFixedPt
  refine ⟨u, fun t ht => ?_⟩
  have hux : u ⟨t, ht⟩ = phiMap n T g hg hgb a u ⟨t, ht⟩ :=
    congr_fun (congr_arg DFunLike.coe hu.symm) ⟨t, ht⟩
  rw [extendIci_of_mem T u ht, hux, phiMap_apply]
  rfl

end MWLitSpModeHalfLineExistence849
