import MWLitHalfLineOriginalGerm883

open Set
open MWLitSpModeContract784 (ModeState Amode Hmode)
open MWLitHalfLineOriginalGerm883
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem finite_ivp (n : Fin 3 → ℤ) {a : ℝ} (ha : 0<a) (ha4 : a<4) (G : ℝ → ModeState)
    (hc : ContinuousOn G (Icc a 4)) (x0 : ModeState) :
    ∃ f : ℝ → ModeState, f a = x0 ∧ ∀ y ∈ Icc a 4,
      HasDerivWithinAt f ((y⁻¹ • Amode + Hmode n) (f y) + G y) (Icc a 4) y := by
  let L := fun y : ℝ => y⁻¹ • Amode + Hmode n
  let K := a⁻¹*‖Amode‖+‖Hmode n‖
  have hK : 0≤K := add_nonneg (mul_nonneg (inv_nonneg.2 ha.le) (norm_nonneg _)) (norm_nonneg _)
  let Kn : NNReal := ⟨K,hK⟩
  have hL (y : ℝ) (hy : a≤y) : ‖L y‖ ≤ K := norm_coeff_le n ha hy
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM0 := (norm_nonneg _).trans (hM a (left_mem_Icc.mpr ha4.le))
  have hgr : Continuous (fun y : ℝ => gronwallBound ‖x0‖ K M (y-a)) :=
    (continuous_iff_continuousAt.mpr (fun y => (hasDerivAt_gronwallBound ‖x0‖ K M y).continuousAt)).comp
      (continuous_id.sub continuous_const)
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := a) (b := 4)).exists_bound_of_continuousOn hgr.continuousOn
  have hR0 := (norm_nonneg _).trans (hR a (left_mem_Icc.mpr ha4.le))
  let cl := fun x : ModeState => fun i j => max (-R) (min R (x i j))
  let v := fun (y : ℝ) (x : ModeState) => L y (cl x) + G y
  let B := K*R + M
  have hB : 0≤B := add_nonneg (mul_nonneg hK hR0) hM0
  have hpl : IsPicardLindelof v a a 4 x0 Kn (B*4) B := by
    refine ⟨⟨le_rfl,ha4.le⟩,by linarith,?_,?_,?_,?_⟩
    · intro y hy
      refine LipschitzOnWith.of_dist_le_mul fun x _ z _ => ?_
      change dist (L y (cl x)+G y) (L y (cl z)+G y) ≤ _
      rw [dist_add_right]
      exact ((coeff_lipschitz n ha hy.1 Kn le_rfl).dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (clampMode_dist_le R x z) hK)
    · intro x _
      change ContinuousOn (fun y : ℝ => (y⁻¹ • Amode (cl x) + Hmode n (cl x)) + G y) _
      exact (((continuousOn_id.inv₀ (fun _ (h : _ ∈ Icc a 4) => (ha.trans_le h.1).ne')).smul
        continuousOn_const).add continuousOn_const).add hc
    · intro y hy x _
      exact (norm_add_le _ _).trans (add_le_add ((L y).le_opNorm (cl x) |>.trans
        (mul_le_mul (hL _ hy.1) (norm_clampMode_le R hR0 x) (norm_nonneg _) hK)) (hM y hy))
    · exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith) : max (4-a) (a-a) ≤ 4) hB
  obtain ⟨f,hf0,hf⟩ := hpl.exists_forall_hasDerivWithinAt_Icc_eq x0
  have hfc : ContinuousOn f (Icc a 4) := fun y hy => (hf y hy).continuousWithinAt
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := fun y => v y (f y))
    (δ := ‖x0‖) (K := K) (ε := M) hfc
    (fun y hy => (hf y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hy))
    (by rw [hf0]) (fun y hy => (norm_add_le _ _).trans (add_le_add ((L y).le_opNorm (cl (f y)) |>.trans
      (mul_le_mul (hL y hy.1) (norm_clampMode_le_norm R hR0 _) (norm_nonneg _) hK)) (hM y (Ico_subset_Icc_self hy))))
  refine ⟨f,hf0,fun y hy => ?_⟩
  have hclf : cl (f y) = f y := clampMode_of_norm_le ((hgr y hy).trans ((le_abs_self _).trans (hR y hy)))
  simpa only [v,hclf] using hf y hy

end Input3ModeSurjectivity
