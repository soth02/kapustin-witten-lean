import MWLitHalfLineHomogeneousODE881
import MWLitModeSolutionSubmodule856
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
/-! Job mwlit-germextend-883-5fc7e9 (MW-LIT-D23-SPMODE-M4-HALFLINE-TO-ORIGINAL-GERM-883-Lean).
Written797 Lemma 5(b)-(c): continue the log pullback of an actual zero-forcing half-line
solution (accepted 881 local ODE) to one original five-clause homogeneous germ.
Route: one Picard-Lindelof application on `[y₁, 4]` (`y₁ = exp(-T)/2`) to the coordinatewise
clamped linear field, Gronwall to remove the clamp, Gronwall uniqueness on `[y₁, exp(-T)]`,
and at `n = 0` the slot-0 projection (which commutes with the coefficient since `Hmode 0 = 0`).
No contract784 theorem stub is used. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
open MWLitSpModeContract784
namespace MWLitHalfLineOriginalGerm883

/-! ## 1. Coordinatewise clamp on the original `ModeState` -/

theorem abs_clamp_le {R : ℝ} (s : ℝ) (hR : 0 ≤ R) : |max (-R) (min R s)| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_clamp_le_abs (R s : ℝ) (hR : 0 ≤ R) : |max (-R) (min R s)| ≤ |s| :=
  abs_le.2 ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg s]) (neg_abs_le s)),
    max_le (by linarith [abs_nonneg s]) (min_le_of_right_le (le_abs_self s))⟩

theorem clamp_of_abs_le {R s : ℝ} (h : |s| ≤ R) : max (-R) (min R s) = s := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [min_eq_right h2, max_eq_right h1]

theorem clamp_lipschitz (R : ℝ) : LipschitzWith 1 (fun s : ℝ => max (-R) (min R s)) :=
  (LipschitzWith.id.const_min R).const_max (-R)

theorem norm_clampMode_le (R : ℝ) (hR : 0 ≤ R) (x : ModeState) :
    ‖(fun i j => max (-R) (min R (x i j)) : ModeState)‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => (pi_norm_le_iff_of_nonneg hR).2 fun j => ?_
  rw [Real.norm_eq_abs]; exact abs_clamp_le _ hR

theorem norm_clampMode_le_norm (R : ℝ) (hR : 0 ≤ R) (x : ModeState) :
    ‖(fun i j => max (-R) (min R (x i j)) : ModeState)‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  refine (abs_clamp_le_abs R _ hR).trans ?_
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)

theorem clampMode_of_norm_le {R : ℝ} {x : ModeState} (h : ‖x‖ ≤ R) :
    (fun i j => max (-R) (min R (x i j)) : ModeState) = x := by
  funext i j
  apply clamp_of_abs_le
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (x i) j).trans ((norm_le_pi_norm x i).trans h)

theorem clampMode_dist_le (R : ℝ) (x z : ModeState) :
    dist (fun i j => max (-R) (min R (x i j)) : ModeState)
      (fun i j => max (-R) (min R (z i j))) ≤ dist x z := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  have h := (clamp_lipschitz R).dist_le_mul (x i j) (z i j)
  rw [NNReal.coe_one, one_mul] at h
  exact h.trans ((dist_le_pi_dist (x i) (z i) j).trans (dist_le_pi_dist x z i))

/-! ## 2. The concrete coefficient `y⁻¹ • Amode + Hmode n` for `y ≥ y₁ > 0` -/

theorem norm_coeff_le (n : Fin 3 → ℤ) {y1 y : ℝ} (hy1 : 0 < y1) (hy : y1 ≤ y) :
    ‖y⁻¹ • Amode + Hmode n‖ ≤ y1⁻¹ * ‖Amode‖ + ‖Hmode n‖ := by
  have hy0 : 0 < y := lt_of_lt_of_le hy1 hy
  calc ‖y⁻¹ • Amode + Hmode n‖ ≤ ‖y⁻¹ • Amode‖ + ‖Hmode n‖ := norm_add_le _ _
    _ ≤ ‖y⁻¹‖ * ‖Amode‖ + ‖Hmode n‖ :=
        add_le_add_right (ContinuousLinearMap.opNorm_smul_le _ _) _
    _ = y⁻¹ * ‖Amode‖ + ‖Hmode n‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy0)]
    _ ≤ y1⁻¹ * ‖Amode‖ + ‖Hmode n‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (inv_anti₀ hy1 hy) (norm_nonneg _)) _

theorem coeff_lipschitz (n : Fin 3 → ℤ) {y1 y : ℝ} (hy1 : 0 < y1) (hy : y1 ≤ y) (K : ℝ≥0)
    (hK : y1⁻¹ * ‖Amode‖ + ‖Hmode n‖ ≤ K) :
    LipschitzWith K (y⁻¹ • Amode + Hmode n : ModeState →L[ℝ] ModeState) :=
  (y⁻¹ • Amode + Hmode n).lipschitz.weaken (by
    rw [← NNReal.coe_le_coe, coe_nnnorm]; exact (norm_coeff_le n hy1 hy).trans hK)

/-! ## 3. Zero mode: `Hmode 0 = 0` and the sine slot of the half-line solution vanishes -/

theorem hmode_zero : Hmode 0 = 0 := by
  have hK : Kmat 0 = 0 := by
    simp [Kmat, xi]
  refine ContinuousLinearMap.ext fun x => ?_
  funext i j
  fin_cases i <;> simp [Hmode, hK]

theorem extendIci_sine_zero (n : Fin 3 → ℤ) (hn : n = 0) (T : ℝ)
    (U : BoundedContinuousFunction (Ici T) ModeState)
    (a : ModeState) (ha : a ∈ EPlusSpace n)
    (hU : IsHalfLineSolution n T (fun _ => 0) (extendIci T U) a) (t : ℝ) :
    extendIci T U t 1 = 0 := by
  subst hn
  by_cases h : t ∈ Ici T
  · have h1 := hU t h
    have hz : ∀ s, halfLineRHS 0 (fun _ => 0) (extendIci T U) s = 0 := by
      intro s; simp [halfLineRHS, hmode_zero]
    simp only [hz, map_zero, integral_zero, add_zero, sub_zero] at h1
    rw [h1]
    obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 ha
    simp [slotMat, slotLin, PiPlusMode]
  · simp [extendIci, h]

/-! ## 4. Exact target -/

theorem halfLine_to_original_germ
    (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (U : BoundedContinuousFunction (Ici T) ModeState)
    (a : ModeState) (ha : a ∈ EPlusSpace n)
    (hU : IsHalfLineSolution n T (fun _ => 0) (extendIci T U) a) :
    ∃ w : GermSpace n, ∀ y : ℝ, 0 < y → y ≤ Real.exp (-T) →
      w.val y = extendIci T U (-Real.log y) := by
  have hvd := MWLitHalfLineHomogeneousODE881.homogeneous_halfLine_log_pullback
    n T hT hSmall U a ha hU
  have hy04 : Real.exp (-T) < 4 := by
    calc Real.exp (-T) < Real.exp (Real.log 4) := Real.exp_lt_exp.2 (by linarith)
      _ = 4 := Real.exp_log (by norm_num)
  set y0 := Real.exp (-T) with hy0_def
  have hy0pos : 0 < y0 := Real.exp_pos _
  set y1 := y0 / 2 with hy1_def
  have hy1pos : 0 < y1 := half_pos hy0pos
  have hy10 : y1 < y0 := by linarith [hy1_def]
  set v : ℝ → ModeState := fun y => extendIci T U (-Real.log y) with hv_def
  set L : ℝ → ModeState →L[ℝ] ModeState := fun y => y⁻¹ • Amode + Hmode n with hL_def
  set K : ℝ := y1⁻¹ * ‖Amode‖ + ‖Hmode n‖ with hK_def
  have hK0 : 0 ≤ K :=
    add_nonneg (mul_nonneg (inv_nonneg.2 hy1pos.le) (norm_nonneg _)) (norm_nonneg _)
  set Kn : ℝ≥0 := ⟨K, hK0⟩ with hKn_def
  have hLnorm : ∀ y, y1 ≤ y → ‖L y‖ ≤ K := fun y hy => norm_coeff_le n hy1pos hy
  have hLlip : ∀ y, y1 ≤ y → LipschitzWith Kn (L y) := fun y hy =>
    coeff_lipschitz n hy1pos hy Kn le_rfl
  have hLcont : ∀ x : ModeState, ContinuousOn (fun y => L y x) (Icc y1 4) := by
    intro x
    have h : (fun y => L y x) = fun y => y⁻¹ • Amode x + Hmode n x := by
      funext y; simp [hL_def]
    rw [h]
    refine ContinuousOn.add (ContinuousOn.smul ?_ continuousOn_const) continuousOn_const
    exact continuousOn_inv₀.mono fun y hy => by
      simp only [mem_compl_iff, mem_singleton_iff]; exact ne_of_gt (lt_of_lt_of_le hy1pos hy.1)
  -- Picard-Lindelof for the clamped field on `[y₁, 4]`
  set x0 : ModeState := v y1 with hx0_def
  set Rc : ℝ := ‖x0‖ * Real.exp (K * 4) + 1 with hRc_def
  have hRc0 : 0 ≤ Rc := by rw [hRc_def]; positivity
  set cl : ModeState → ModeState := fun x i j => max (-Rc) (min Rc (x i j)) with hcl_def
  have hKRc : 0 ≤ K * Rc := mul_nonneg hK0 hRc0
  have hpl : IsPicardLindelof (fun y x => L y (cl x)) y1 y1 4 x0 Kn (K * Rc * 4) (K * Rc) := by
    refine ⟨⟨le_rfl, by linarith⟩, by linarith, ?_, ?_, ?_, ?_⟩
    · intro y hy
      refine LipschitzOnWith.of_dist_le_mul fun x _ z _ => ?_
      calc dist (L y (cl x)) (L y (cl z)) ≤ Kn * dist (cl x) (cl z) :=
            (hLlip y hy.1).dist_le_mul _ _
        _ ≤ Kn * dist x z :=
            mul_le_mul_of_nonneg_left (clampMode_dist_le Rc x z) (NNReal.coe_nonneg Kn)
    · intro x _
      exact hLcont (cl x)
    · intro y hy x _
      calc ‖L y (cl x)‖ ≤ ‖L y‖ * ‖cl x‖ := (L y).le_opNorm _
        _ ≤ K * Rc := mul_le_mul (hLnorm y hy.1) (norm_clampMode_le Rc hRc0 x)
            (norm_nonneg _) hK0
    · have : max (4 - y1) (y1 - y1) ≤ 4 := max_le (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left this hKRc
  obtain ⟨f, hf0, hf⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq x0
  have hfc : ContinuousOn f (Icc y1 4) := fun y hy => (hf y hy).continuousWithinAt
  have hfIci : ∀ y ∈ Ico y1 4, ∀ {g' : ModeState},
      HasDerivWithinAt f g' (Icc y1 4) y → HasDerivWithinAt f g' (Ici y) y :=
    fun y hy _ h => h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy)
  -- Gronwall: the clamp is never active
  have hbound : ∀ y ∈ Icc y1 4, ‖f y‖ ≤ ‖x0‖ * Real.exp (K * 4) := by
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := f)
      (f' := fun y => L y (cl (f y))) (δ := ‖x0‖) (K := K) (ε := 0) hfc
      (fun y hy => hfIci y hy (hf y (Ico_subset_Icc_self hy))) (le_of_eq (by rw [hf0]))
      (fun y hy => by
        calc ‖L y (cl (f y))‖ ≤ ‖L y‖ * ‖cl (f y)‖ := (L y).le_opNorm _
          _ ≤ K * ‖f y‖ := mul_le_mul (hLnorm y hy.1) (norm_clampMode_le_norm Rc hRc0 _)
              (norm_nonneg _) hK0
          _ = K * ‖f y‖ + 0 := (add_zero _).symm)
    intro y hy
    have h1 := hg y hy
    rw [gronwallBound_ε0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (by linarith [hy.2]) hK0
  have hclf : ∀ y ∈ Icc y1 4, cl (f y) = f y := fun y hy =>
    clampMode_of_norm_le ((hbound y hy).trans (by linarith [hRc_def]))
  have hfode : ∀ y ∈ Icc y1 4, HasDerivWithinAt f (L y (f y)) (Icc y1 4) y := by
    intro y hy
    have h : HasDerivWithinAt f (L y (cl (f y))) (Icc y1 4) y := hf y hy
    rw [hclf y hy] at h
    exact h
  -- uniqueness against the accepted 881 log pullback on `[y₁, exp(-T)]`
  have hvc : ContinuousOn v (Icc y1 y0) := by
    have hlog : ContinuousOn (fun y : ℝ => -Real.log y) (Icc y1 y0) :=
      (Real.continuousOn_log.mono fun y hy => by
        simp only [mem_compl_iff, mem_singleton_iff]
        exact ne_of_gt (lt_of_lt_of_le hy1pos hy.1)).neg
    have hmaps : MapsTo (fun y : ℝ => -Real.log y) (Icc y1 y0) (Ici T) := by
      intro y hy
      have : Real.log y ≤ Real.log y0 := Real.log_le_log (lt_of_lt_of_le hy1pos hy.1) hy.2
      rw [hy0_def, Real.log_exp] at this
      show T ≤ -Real.log y
      linarith
    exact (MWLitSpModeHalfLineExistence849.continuousOn_extendIci T U).comp hlog hmaps
  have hfv : EqOn f v (Icc y1 y0) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun y x => L y x) (s := fun _ => univ) (K := Kn)
      (fun y hy => (hLlip y hy.1).lipschitzOnWith) (hfc.mono (Icc_subset_Icc_right hy04.le))
      (fun y hy => hfIci y ⟨hy.1, by linarith [hy.2]⟩ (hfode y ⟨hy.1, by linarith [hy.2]⟩))
      (fun _ _ => mem_univ _) hvc
      (fun y hy => (hvd y ⟨lt_of_lt_of_le hy1pos hy.1, hy.2⟩).hasDerivWithinAt)
      (fun _ _ => mem_univ _) hf0
  -- zero-mode sine projection
  set Q : ModeState →L[ℝ] ModeState :=
    LinearMap.toContinuousLinearMap
      (LinearMap.pi ![LinearMap.proj (0 : Fin 2), 0] : ModeState →ₗ[ℝ] ModeState) with hQ_def
  have hQ1 : ∀ x : ModeState, Q x 1 = 0 := by intro x; simp [hQ_def]
  have hQid : ∀ x : ModeState, x 1 = 0 → Q x = x := by
    intro x hx; funext i; fin_cases i
    · simp [hQ_def]
    · simp [hQ_def, hx]
  have hQA : ∀ x : ModeState, Q (Amode x) = Amode (Q x) := by
    intro x; funext i; fin_cases i
    · simp [hQ_def, Amode, slotMat, slotLin]
    · simp [hQ_def, Amode, slotMat, slotLin]
  set P : ModeState →L[ℝ] ModeState :=
    if n = 0 then Q else ContinuousLinearMap.id ℝ ModeState with hP_def
  have hPL : ∀ y x, P (L y x) = L y (P x) := by
    intro y x
    by_cases hn : n = 0
    · simp [hP_def, hn, hL_def, hmode_zero, hQA]
    · simp [hP_def, hn]
  have hPv : ∀ y, P (v y) = v y := by
    intro y
    by_cases hn : n = 0
    · have hP : P = Q := by simp [hP_def, hn]
      rw [hP]
      exact hQid _ (extendIci_sine_zero n hn T U a ha hU _)
    · simp [hP_def, hn]
  have hP1 : n = 0 → ∀ x, P x 1 = 0 := by
    intro hn x
    have hP : P = Q := by simp [hP_def, hn]
    rw [hP]; exact hQ1 x
  -- the original supported germ
  set w0 : ℝ → ModeState := fun y =>
    if y ∈ Ioc 0 y0 then v y else if y ∈ Ioc 0 4 then f y else 0 with hw0_def
  set w : ℝ → ModeState := fun y => P (w0 y) with hw_def
  have hw0v : ∀ y ∈ Ioc 0 y0, w0 y = v y := fun y hy => by simp only [hw0_def, if_pos hy]
  have hw0f : ∀ y ∈ Icc y1 4, w0 y = f y := by
    intro y hy
    by_cases h : y ∈ Ioc 0 y0
    · rw [hw0v y h]; exact (hfv ⟨hy.1, h.2⟩).symm
    · simp only [hw0_def, if_neg h,
        if_pos (show y ∈ Ioc 0 4 from ⟨lt_of_lt_of_le hy1pos hy.1, hy.2⟩)]
  have hw0z : ∀ y, y ∉ Ioc 0 4 → w0 y = 0 := by
    intro y hy
    have h : y ∉ Ioc 0 y0 := fun h => hy ⟨h.1, h.2.trans hy04.le⟩
    simp only [hw0_def, if_neg h, if_neg hy]
  have hsupp : EqOn w 0 (Ioc (0 : ℝ) 4)ᶜ := by
    intro y hy
    show P (w0 y) = 0
    rw [hw0z y hy, map_zero]
  have hw4 : ContinuousWithinAt w (Ioc (0 : ℝ) 4) 4 := by
    have h1 : ContinuousWithinAt w0 (Icc y1 4) 4 :=
      (hfc 4 ⟨by linarith, le_rfl⟩).congr (fun y hy => hw0f y hy) (hw0f 4 ⟨by linarith, le_rfl⟩)
    have h2 : Icc y1 4 ∈ 𝓝[Ioc 0 4] (4 : ℝ) :=
      mem_nhdsWithin.2 ⟨Ioi y1, isOpen_Ioi, (by linarith : y1 < 4),
        fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩
    exact P.continuous.continuousAt.comp_continuousWithinAt (h1.mono_of_mem_nhdsWithin h2)
  have hwode : ∀ y ∈ Ioo (0 : ℝ) 4, HasDerivAt w ((y⁻¹ • Amode + Hmode n) (w y)) y := by
    intro y hy
    have hw0d : HasDerivAt w0 (L y (w0 y)) y := by
      rcases lt_or_le y y0 with hlt | hle
      · have hev : w0 =ᶠ[𝓝 y] v := by
          filter_upwards [Ioo_mem_nhds hy.1 hlt] with z hz using hw0v z ⟨hz.1, hz.2.le⟩
        rw [hw0v y ⟨hy.1, hlt.le⟩]
        exact (hvd y ⟨hy.1, hlt⟩).congr_of_eventuallyEq hev
      · have hy1y : y1 < y := lt_of_lt_of_le hy10 hle
        have hev : w0 =ᶠ[𝓝 y] f := by
          filter_upwards [Ioo_mem_nhds hy1y hy.2] with z hz using hw0f z ⟨hz.1.le, hz.2.le⟩
        rw [hw0f y ⟨hy1y.le, hy.2.le⟩]
        exact ((hfode y ⟨hy1y.le, hy.2.le⟩).hasDerivAt
          (Icc_mem_nhds hy1y hy.2)).congr_of_eventuallyEq hev
    have h := (P.hasFDerivAt (x := w0 y)).comp_hasDerivAt y hw0d
    rw [hPL] at h
    exact h
  have hUb : ∀ t, ‖extendIci T U t‖ ≤ ‖U‖ := by
    intro t; unfold extendIci; split_ifs with h
    · exact U.norm_coe_le_norm _
    · simp
  obtain ⟨Bf, hBf⟩ := (isCompact_Icc (a := y1) (b := 4)).exists_bound_of_continuousOn hfc
  have hwb : ∃ B : ℝ, ∀ y ∈ Ioo (0 : ℝ) 4, ‖w y‖ ≤ B := by
    refine ⟨‖P‖ * max ‖U‖ Bf, fun y hy => ?_⟩
    show ‖P (w0 y)‖ ≤ _
    refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    by_cases h : y ∈ Ioc 0 y0
    · rw [hw0v y h]; exact (hUb _).trans (le_max_left _ _)
    · have hy1y : y1 ≤ y := by
        simp only [mem_Ioc, not_and, not_le] at h
        linarith [h hy.1]
      rw [hw0f y ⟨hy1y, hy.2.le⟩]
      exact (hBf y ⟨hy1y, hy.2.le⟩).trans (le_max_right _ _)
  have hmem : IsHomogeneousModeSolution n w :=
    ⟨fun hn y => hP1 hn (w0 y), hsupp, hw4, hwode, hwb⟩
  refine ⟨⟨w, Submodule.subset_span hmem⟩, fun y hy0 hyle => ?_⟩
  show P (w0 y) = extendIci T U (-Real.log y)
  rw [hw0v y ⟨hy0, hyle⟩]
  exact hPv y

end MWLitHalfLineOriginalGerm883
