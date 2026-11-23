import Input2OrdinaryTangentialCutoff181
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace Input2OrdinaryCompactMultiplier196
theorem ordinary_compact_multiplier
    (d : KWTargetApproximation.Data)
    (L : Set (Fin 3 → ℝ)) (hL : IsCompact L)
    (hB : ∀ x ∈ L,
      0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) :
    ∃ chi : (Fin 3 → ℝ) → ℝ,
      ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧
      tsupport chi ⊆ {x : Fin 3 → ℝ |
        0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]} ∧
      (∀ x ∈ L, chi x = 1) ∧
      (∃ C : ℝ, ∀ x, |chi x| ≤ C ∧
        ∀ j : Fin 3, |fderiv ℝ chi x (Pi.single j 1)| ≤ C) := by
  open scoped Manifold in
  let B3 : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  have hB3_eq : B3 = fun x : Fin 3 → ℝ =>
      Real.sqrt ((x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2) := by
    funext x
    exact Input2OrdinaryPhaseRegularity142.B_spatial d x
  have hB3_cont : Continuous B3 := by
    rw [hB3_eq]
    have hpr : Continuous (fun x : Fin 3 → ℝ => x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) :=
      (((continuous_apply (0 : Fin 3)).pow 2).sub
        ((continuous_apply (1 : Fin 3)).pow 2)).sub continuous_const
    have hpi : Continuous (fun x : Fin 3 → ℝ => 2 * x 0 * x 1) :=
      (continuous_const.mul (continuous_apply (0 : Fin 3))).mul
        (continuous_apply (1 : Fin 3))
    exact ((hpr.pow 2).add (hpi.pow 2)).sqrt
  let U : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ |
    0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]}
  have hU_open : IsOpen U := isOpen_lt continuous_const hB3_cont
  have hLU : L ⊆ U := fun x hx => hB x hx
  obtain ⟨C, hC_comp, hLC_int, hCU⟩ := exists_compact_between hL hU_open hLU
  obtain ⟨D, hD_comp, hLD_int, hDC_int⟩ :=
    exists_compact_between hL isOpen_interior hLC_int
  have hdisj : Disjoint (interior C)ᶜ D :=
    Set.disjoint_left.mpr (fun x hxC hxD => hxC (hDC_int hxD))
  obtain ⟨f, hf0, hf1, hfIcc⟩ :=
    exists_smooth_zero_one_of_isClosed 𝓘(ℝ, Fin 3 → ℝ)
      isOpen_interior.isClosed_compl hD_comp.isClosed hdisj
  let chi : (Fin 3 → ℝ) → ℝ := f
  have hchi_smooth : ContDiff ℝ ∞ chi := f.contMDiff.contDiff
  have hsupp_sub : Function.support chi ⊆ C := by
    intro x hx
    by_contra hxC
    have h0 : chi x = 0 := hf0 (fun hx_int => hxC (interior_subset hx_int))
    exact hx h0
  have htsupp_C : tsupport chi ⊆ C :=
    closure_minimal hsupp_sub hC_comp.isClosed
  have htsupp_comp : IsCompact (tsupport chi) :=
    IsCompact.of_isClosed_subset hC_comp (isClosed_tsupport chi) htsupp_C
  have hchi_comp : HasCompactSupport chi := htsupp_comp
  have _hfderiv_comp : HasCompactSupport (fderiv ℝ chi) := hchi_comp.fderiv ℝ
  have _htsupp_fderiv : tsupport (fderiv ℝ chi) ⊆ tsupport chi :=
    tsupport_fderiv_subset ℝ
  have hfderiv_cont : Continuous (fderiv ℝ chi) :=
    hchi_smooth.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := htsupp_comp.exists_bound_of_continuousOn hfderiv_cont.continuousOn
  have hfderiv_bound : ∀ x : Fin 3 → ℝ, ‖fderiv ℝ chi x‖ ≤ max M 1 := by
    intro x
    by_cases hx : x ∈ tsupport chi
    · exact (hM x hx).trans (le_max_left M 1)
    · rw [fderiv_of_not_mem_tsupport ℝ hx, norm_zero]
      exact zero_le_one.trans (le_max_right M 1)
  have hsingle_norm : ∀ j : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ)‖ ≤ 1 := by
    intro j
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases hij : i = j
    · subst hij
      simp
    · simp [Pi.single_eq_of_ne hij]
  refine ⟨chi, hchi_smooth, hchi_comp, htsupp_C.trans hCU,
    fun x hxL => hf1 (interior_subset (hLD_int hxL)),
    ⟨max M 1, fun x => ⟨?_, ?_⟩⟩⟩
  · rw [abs_of_nonneg (hfIcc x).1]
    exact (hfIcc x).2.trans (le_max_right M 1)
  · intro j
    calc |fderiv ℝ chi x (Pi.single j 1)|
        = ‖fderiv ℝ chi x (Pi.single j 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ chi x‖ * ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ)‖ :=
          (fderiv ℝ chi x).le_opNorm (Pi.single j 1)
      _ ≤ ‖fderiv ℝ chi x‖ * 1 :=
          mul_le_mul_of_nonneg_left (hsingle_norm j) (norm_nonneg _)
      _ = ‖fderiv ℝ chi x‖ := mul_one _
      _ ≤ max M 1 := hfderiv_bound x
end Input2OrdinaryCompactMultiplier196
