import MWLitModeSolutionSubmodule856
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
set_option autoImplicit false
noncomputable section
namespace MWLitGermInteriorUniqueness867
theorem interior_evaluation_injective (n : Fin 3 → ℤ) (y0 : ℝ)
    (hy0 : 0 < y0) (hy4 : y0 < 4) :
    Function.Injective (fun w : MWLitSpModeContract784.GermSpace n => w.val y0) := by
  intro w1 w2 heq0
  dsimp only at heq0
  have hw1 : MWLitSpModeContract784.IsHomogeneousModeSolution n w1.val :=
    (MWLitModeSolutionSubmodule856.mem_germSpace_iff n w1.val).mp w1.property
  have hw2 : MWLitSpModeContract784.IsHomogeneousModeSolution n w2.val :=
    (MWLitModeSolutionSubmodule856.mem_germSpace_iff n w2.val).mp w2.property
  rcases hw1 with ⟨_, hw1_ext, hw1_cont4, hw1_ode, _⟩
  rcases hw2 with ⟨_, hw2_ext, hw2_cont4, hw2_ode, _⟩
  have hlip : ∀ (a : ℝ), 0 < a → ∀ t : ℝ, a ≤ t →
      LipschitzOnWith
        (Real.toNNReal (a⁻¹ * ‖MWLitSpModeContract784.Amode‖ + ‖MWLitSpModeContract784.Hmode n‖))
        (fun x : MWLitSpModeContract784.ModeState =>
          ((t⁻¹ • MWLitSpModeContract784.Amode + MWLitSpModeContract784.Hmode n) x))
        Set.univ := by
    intro a ha t hat
    refine LipschitzOnWith.of_dist_le' (fun x _ y _ => ?_)
    have ht_pos : 0 < t := lt_of_lt_of_le ha hat
    have hinv_le : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha hat
    have hnorm_t : ‖t⁻¹ • MWLitSpModeContract784.Amode + MWLitSpModeContract784.Hmode n‖ ≤
        a⁻¹ * ‖MWLitSpModeContract784.Amode‖ + ‖MWLitSpModeContract784.Hmode n‖ := by
      calc ‖t⁻¹ • MWLitSpModeContract784.Amode + MWLitSpModeContract784.Hmode n‖
        _ ≤ ‖t⁻¹ • MWLitSpModeContract784.Amode‖ + ‖MWLitSpModeContract784.Hmode n‖ :=
          norm_add_le _ _
        _ ≤ ‖t⁻¹‖ * ‖MWLitSpModeContract784.Amode‖ + ‖MWLitSpModeContract784.Hmode n‖ :=
          add_le_add_right (ContinuousLinearMap.opNorm_smul_le t⁻¹ MWLitSpModeContract784.Amode) _
        _ = t⁻¹ * ‖MWLitSpModeContract784.Amode‖ + ‖MWLitSpModeContract784.Hmode n‖ := by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht_pos))]
        _ ≤ a⁻¹ * ‖MWLitSpModeContract784.Amode‖ + ‖MWLitSpModeContract784.Hmode n‖ :=
          add_le_add_right
            (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg MWLitSpModeContract784.Amode)) _
    exact (ContinuousLinearMap.dist_le_opNorm
      (t⁻¹ • MWLitSpModeContract784.Amode + MWLitSpModeContract784.Hmode n) x y).trans
      (mul_le_mul_of_nonneg_right hnorm_t dist_nonneg)
  have heq_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 4, w1.val y = w2.val y := by
    intro y hy
    rcases le_or_lt y y0 with hy_le | hy_gt
    · have hsub : Set.Icc y y0 ⊆ Set.Ioo (0 : ℝ) 4 :=
        fun t ht => ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hy4⟩
      have huniq : Set.EqOn w1.val w2.val (Set.Icc y y0) :=
        ODE_solution_unique_of_mem_Icc_left
          (v := fun t x => (t⁻¹ • MWLitSpModeContract784.Amode + MWLitSpModeContract784.Hmode n) x)
          (s := fun _ => Set.univ)
          (K := Real.toNNReal (y⁻¹ * ‖MWLitSpModeContract784.Amode‖ + ‖MWLitSpModeContract784.Hmode n‖))
          (fun t ht => hlip y hy.1 t (le_of_lt ht.1))
          (HasDerivAt.continuousOn (fun t ht => hw1_ode t (hsub ht)))
          (fun t ht => (hw1_ode t (hsub (Set.Ioc_subset_Icc_self ht))).hasDerivWithinAt)
          (fun _ _ => trivial)
          (HasDerivAt.continuousOn (fun t ht => hw2_ode t (hsub ht)))
          (fun t ht => (hw2_ode t (hsub (Set.Ioc_subset_Icc_self ht))).hasDerivWithinAt)
          (fun _ _ => trivial)
          heq0
      exact huniq ⟨le_rfl, hy_le⟩
    · have hsub : Set.Icc y0 y ⊆ Set.Ioo (0 : ℝ) 4 :=
        fun t ht => ⟨lt_of_lt_of_le hy0 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
      have huniq : Set.EqOn w1.val w2.val (Set.Icc y0 y) :=
        ODE_solution_unique_of_mem_Icc_right
          (v := fun t x => (t⁻¹ • MWLitSpModeContract784.Amode + MWLitSpModeContract784.Hmode n) x)
          (s := fun _ => Set.univ)
          (K := Real.toNNReal (y0⁻¹ * ‖MWLitSpModeContract784.Amode‖ + ‖MWLitSpModeContract784.Hmode n‖))
          (fun t ht => hlip y0 hy0 t ht.1)
          (HasDerivAt.continuousOn (fun t ht => hw1_ode t (hsub ht)))
          (fun t ht => (hw1_ode t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
          (fun _ _ => trivial)
          (HasDerivAt.continuousOn (fun t ht => hw2_ode t (hsub ht)))
          (fun t ht => (hw2_ode t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
          (fun _ _ => trivial)
          heq0
      exact huniq ⟨le_of_lt hy_gt, le_rfl⟩
  have heq_4 : w1.val 4 = w2.val 4 := by
    have hw1_Ioo4 : Filter.Tendsto w1.val (nhdsWithin 4 (Set.Ioo (0 : ℝ) 4)) (nhds (w1.val 4)) :=
      hw1_cont4.mono Set.Ioo_subset_Ioc_self
    have hw2_Ioo4 : Filter.Tendsto w2.val (nhdsWithin 4 (Set.Ioo (0 : ℝ) 4)) (nhds (w2.val 4)) :=
      hw2_cont4.mono Set.Ioo_subset_Ioc_self
    have hw1_to_w2 : Filter.Tendsto w2.val (nhdsWithin 4 (Set.Ioo (0 : ℝ) 4)) (nhds (w1.val 4)) :=
      tendsto_nhdsWithin_congr heq_Ioo hw1_Ioo4
    haveI : Filter.NeBot (nhdsWithin 4 (Set.Ioo (0 : ℝ) 4)) :=
      right_nhdsWithin_Ioo_neBot (by norm_num : (0 : ℝ) < 4)
    exact tendsto_nhds_unique hw1_to_w2 hw2_Ioo4
  apply Subtype.ext
  funext y
  by_cases hy_Ioc : y ∈ Set.Ioc (0 : ℝ) 4
  · rcases lt_or_eq_of_le hy_Ioc.2 with hy_lt | rfl
    · exact heq_Ioo y ⟨hy_Ioc.1, hy_lt⟩
    · exact heq_4
  · exact (hw1_ext hy_Ioc).trans (hw2_ext hy_Ioc).symm
theorem germSpace_finiteDimensional (n : Fin 3 → ℤ) :
    FiniteDimensional ℝ (MWLitSpModeContract784.GermSpace n) := by
  let eval1 : MWLitSpModeContract784.GermSpace n →ₗ[ℝ] MWLitSpModeContract784.ModeState :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => MWLitSpModeContract784.ModeState) (1 : ℝ)) ∘ₗ
      (MWLitSpModeContract784.GermSpace n).subtype
  exact FiniteDimensional.of_injective eval1
    (interior_evaluation_injective n 1 (by norm_num) (by norm_num))
end MWLitGermInteriorUniqueness867
