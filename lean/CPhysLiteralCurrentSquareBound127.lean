import CPhysFrameMatrixActionAlgebra107
import CPhysFrameMatrixActionLinearity108
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysLiteralCurrentSquareBound127
open KWCPhys363
open CPhysFrameMatrixActionAlgebra107 CPhysFrameMatrixActionLinearity108

noncomputable def B1 (h : ℝ) : Mat24 := X * (M h).transpose * Y
noncomputable def B2 (h : ℝ) : Mat24 :=
  X * (M h).transpose * V0 h - (1 / 2 : ℝ) • X

theorem square_nonneg (v : C24) : 0 ≤ square v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem coord_square_le (v : C24) (i : Fin 24) : ‖v i‖ ^ 2 ≤ square v := by
  exact Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ i)

theorem norm_sq_le_square (v : C24) : ‖v‖ ^ 2 ≤ square v := by
  have hn : ‖v‖ ≤ Real.sqrt (square v) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    nlinarith [coord_square_le v i, Real.sq_sqrt (square_nonneg v), norm_nonneg (v i),
      Real.sqrt_nonneg (square v)]
  nlinarith [Real.sq_sqrt (square_nonneg v), norm_nonneg v, Real.sqrt_nonneg (square v)]

theorem mv_norm_le (B : Mat24) (v : C24) :
    ‖mv B v‖ ≤ 24 * ‖(fun i k => B i k : Fin 24 → Fin 24 → ℝ)‖ * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  calc
    ‖mv B v i‖ ≤ ∑ k : Fin 24, ‖(B i k : ℂ) * v k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 24, ‖(fun i k => B i k : Fin 24 → Fin 24 → ℝ)‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (le_trans (norm_le_pi_norm (fun k => B i k) k)
        (norm_le_pi_norm (fun i k => B i k) i))
        (norm_le_pi_norm v k) (norm_nonneg _) (norm_nonneg _)
    _ = 24 * ‖(fun i k => B i k : Fin 24 → Fin 24 → ℝ)‖ * ‖v‖ := by simp; ring

theorem pairing_sq_le (u w : C24) :
    (∑ k : Fin 24, starRingEnd ℂ (u k) * w k).re ^ 2 ≤
      576 * square u * ‖w‖ ^ 2 := by
  have hb : |(∑ k : Fin 24, starRingEnd ℂ (u k) * w k).re| ≤ 24 * ‖u‖ * ‖w‖ := by
    calc
      _ ≤ ‖∑ k : Fin 24, starRingEnd ℂ (u k) * w k‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ k : Fin 24, ‖starRingEnd ℂ (u k) * w k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin 24, ‖u‖ * ‖w‖ := by
        apply Finset.sum_le_sum
        intro k _
        simp only [norm_mul, Complex.norm_conj]
        exact mul_le_mul (norm_le_pi_norm u k) (norm_le_pi_norm w k)
          (norm_nonneg _) (norm_nonneg _)
      _ = 24 * ‖u‖ * ‖w‖ := by simp; ring
  calc
    _ ≤ (24 * ‖u‖ * ‖w‖) ^ 2 := by
      nlinarith [sq_nonneg (|(∑ k : Fin 24, starRingEnd ℂ (u k) * w k).re|),
        abs_nonneg ((∑ k : Fin 24, starRingEnd ℂ (u k) * w k).re),
        sq_abs ((∑ k : Fin 24, starRingEnd ℂ (u k) * w k).re)]
    _ = 576 * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ 576 * square u * ‖w‖ ^ 2 := by gcongr; exact norm_sq_le_square u

theorem height_facts (h : ℝ) (hh : (1 / 2 : ℝ) ≤ h) (ht : h < 1) :
    0 < s h ∧ (s h)^2 = p h := by
  have hp : 0 < p h := by unfold p; nlinarith
  exact ⟨Real.sqrt_pos.2 hp, Real.sq_sqrt hp.le⟩

theorem canceled_current (h : ℝ) (u f : C24) (hs : s h ≠ 0) :
    (s h : ℂ) • mv X
      (mv (M h).transpose (mv (C h) f + mv (V0 h) u) - (1 / 2 : ℂ) • u) =
    mv (B1 h) f + (s h : ℂ) • mv (B2 h) u := by
  have hsub (B : Mat24) (v w : C24) : mv B (v - w) = mv B v - mv B w := by
    have hn : mv B (-w) = -mv B w := by simpa using mv_smul_vec B (-1) w
    simpa [sub_eq_add_neg, hn] using mv_add_vec B v (-w)
  rw [hsub, mv_add_vec, mv_add_vec, mv_smul_vec]
  simp only [C, mv_smul_mat, mv_smul_vec, B1, B2, mv_mul, mv_sub_mat,
    mv_smul_mat, smul_add, smul_sub, smul_smul]
  have hc : (s h : ℂ) * ((s h)⁻¹ : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hs, Complex.ofReal_one]
  rw [hc, one_smul]
  module

theorem coefficients_continuous :
    ContinuousOn B1 (Set.Icc (1 / 2 : ℝ) 1) ∧
    ContinuousOn B2 (Set.Icc (1 / 2 : ℝ) 1) := by
  have hp : Continuous p := by unfold p; fun_prop
  have hs : Continuous s := Real.continuous_sqrt.comp hp
  have hm : Continuous M := by unfold M; fun_prop
  have hv : ContinuousOn V0 (Set.Icc (1 / 2 : ℝ) 1) := by
    intro h hh
    have hd : h * q h ≠ 0 := by unfold q; nlinarith [sq_nonneg h, hh.1]
    have hq : ContinuousAt (fun x : ℝ => x * q x) h := by unfold q; fun_prop
    have hc1 : ContinuousAt (fun x => p x / (x * q x)) h := hp.continuousAt.div hq hd
    have hc2 : ContinuousAt (fun x : ℝ => (1 + 3*x^2) / (x * q x)) h := by
      apply ContinuousAt.div _ hq hd
      fun_prop
    exact ((hc1.smul continuousAt_const).add (hc2.smul continuousAt_const)).continuousWithinAt
  constructor
  · unfold B1
    fun_prop
  · unfold B2
    exact (((continuous_const.matrix_mul hm.matrix_transpose).continuousOn.mul hv).sub
      continuousOn_const)

theorem uniform_coefficients : ∃ R : ℝ, 0 ≤ R ∧
    ∀ h ∈ Set.Icc (1 / 2 : ℝ) 1,
      ‖(fun i k => B1 h i k : Fin 24 → Fin 24 → ℝ)‖ ≤ R ∧
      ‖(fun i k => B2 h i k : Fin 24 → Fin 24 → ℝ)‖ ≤ R := by
  obtain ⟨r1, hr1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun h => (fun i k => B1 h i k : Fin 24 → Fin 24 → ℝ)) coefficients_continuous.1
  obtain ⟨r2, hr2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun h => (fun i k => B2 h i k : Fin 24 → Fin 24 → ℝ)) coefficients_continuous.2
  refine ⟨max 0 (max r1 r2), le_max_left _ _, ?_⟩
  intro h hh
  constructor
  · exact (hr1 h hh).trans ((le_max_left r1 r2).trans (le_max_right 0 _))
  · exact (hr2 h hh).trans ((le_max_right r1 r2).trans (le_max_right 0 _))

theorem literal_current_square_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ) (u f : KWCPhys363.C24),
      (1 / 2 : ℝ) ≤ h → h < 1 →
      let Z : KWCPhys363.C24 :=
        KWCPhys363.mv (KWCPhys363.M h).transpose
          (KWCPhys363.mv (KWCPhys363.C h) f + KWCPhys363.mv (KWCPhys363.V0 h) u) -
          (1 / 2 : ℂ) • u
      (∑ k : Fin 24, starRingEnd ℂ (u k) *
          (((KWCPhys363.s h : ℂ) • KWCPhys363.mv KWCPhys363.X Z) k)).re ^ 2 ≤
        C * (KWCPhys363.square u * KWCPhys363.square f +
          KWCPhys363.p h * (KWCPhys363.square u) ^ 2) := by
  obtain ⟨R, hR, hb⟩ := uniform_coefficients
  refine ⟨663552 * R^2, by positivity, ?_⟩
  intro h u f hh ht
  dsimp only
  rw [canceled_current h u f (ne_of_gt (height_facts h hh ht).1)]
  let w : C24 := mv (B1 h) f + (s h : ℂ) • mv (B2 h) u
  have hb1 := (hb h ⟨hh, ht.le⟩).1
  have hb2 := (hb h ⟨hh, ht.le⟩).2
  have hs := (height_facts h hh ht).1.le
  have hs2 := (height_facts h hh ht).2
  have hn : ‖w‖ ≤ 24 * R * ‖f‖ + s h * (24 * R * ‖u‖) := by
    calc
      ‖w‖ ≤ ‖mv (B1 h) f‖ + ‖(s h : ℂ) • mv (B2 h) u‖ := norm_add_le _ _
      _ = ‖mv (B1 h) f‖ + s h * ‖mv (B2 h) u‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
      _ ≤ 24 * R * ‖f‖ + s h * (24 * R * ‖u‖) := by
        gcongr
        · exact (mv_norm_le _ _).trans (by gcongr)
        · exact (mv_norm_le _ _).trans (by gcongr)
  have hn2 : ‖w‖^2 ≤ 1152 * R^2 * (square f + p h * square u) := by
    calc
      ‖w‖^2 ≤ (24 * R * ‖f‖ + s h * (24 * R * ‖u‖))^2 := by
        gcongr
      _ ≤ 2 * (24 * R * ‖f‖)^2 + 2 * (s h * (24 * R * ‖u‖))^2 := by
        nlinarith [sq_nonneg (24 * R * ‖f‖ - s h * (24 * R * ‖u‖))]
      _ = 1152 * R^2 * (‖f‖^2 + p h * ‖u‖^2) := by simp only [mul_pow, hs2]; ring
      _ ≤ 1152 * R^2 * (square f + p h * square u) := by
        have hp : 0 ≤ p h := by rw [← hs2]; positivity
        gcongr
        · exact norm_sq_le_square f
        · exact norm_sq_le_square u
  have hsu := square_nonneg u
  calc
    _ ≤ 576 * square u * ‖w‖^2 := pairing_sq_le u w
    _ ≤ 576 * square u * (1152 * R^2 * (square f + p h * square u)) :=
      mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = 663552 * R^2 * (square u * square f + p h * (square u)^2) := by ring
end CPhysLiteralCurrentSquareBound127
