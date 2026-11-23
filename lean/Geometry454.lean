import Defs454
set_option autoImplicit false
noncomputable section
namespace KWNamed454
open KWCoordinateLaplacian
open KWEnergyStepC3AK083N361
open KWEnergyStepC3PT392Bridge416

noncomputable def vec (q : Point) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q.1, q.2.1, q.2.2]

theorem enorm_eq_norm (q : Point) : enorm q = ‖vec q‖ := by
  simp [enorm, EuclideanSpace.norm_eq, vec, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]

theorem egrad_eq_norm (f : Point → ℝ) (q : Point) :
    egrad f q = ‖vec (deriv (xSlice f q) q.1, deriv (wSlice f q) q.2.1,
      deriv (ySlice f q) q.2.2)‖ :=
  enorm_eq_norm (deriv (xSlice f q) q.1, deriv (wSlice f q) q.2.1,
    deriv (ySlice f q) q.2.2)

theorem enorm_add (q z : Point) : enorm (q+z) ≤ enorm q + enorm z := by
  simp only [enorm_eq_norm]
  have he : vec (q+z) = vec q + vec z := by
    ext i; fin_cases i <;> rfl
  rw [he]
  exact norm_add_le _ _

theorem enorm_smul (r : ℝ) (z : Point) : enorm (r • z) = |r| * enorm z := by
  simp only [enorm_eq_norm]
  have he : vec (r • z) = r • vec z := by
    ext i; fin_cases i <;> rfl
  rw [he, norm_smul, Real.norm_eq_abs]

theorem height_le_enorm (q : Point) : |q.2.2| ≤ enorm q := by
  unfold enorm
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  nlinarith [sq_nonneg q.1, sq_nonneg q.2.1, sq_abs q.2.2]

theorem radius_eq_enorm (p : ℝ) (q : Point) : Rp p q = enorm (q.1-p,q.2.1,q.2.2) := by
  rw [Rp_eq]
  rfl

theorem ball_geometry (p dp : ℝ) (q z : Point)
    (hy : 0 < q.2.2) (hR : Rp p q < dp) (hz : enorm z ≤ 1) :
    let s : Point := (q.1+(q.2.2/4)*z.1, q.2.1+(q.2.2/4)*z.2.1,
      q.2.2+(q.2.2/4)*z.2.2)
    3*q.2.2/4 ≤ s.2.2 ∧ 0 < s.2.2 ∧
      Rp p s ≤ (5/4)*Rp p q ∧ Rp p s < 2*dp := by
  dsimp
  have hzy := (height_le_enorm z).trans hz
  have hzlo := (abs_le.mp hzy).1
  have hyR : q.2.2 ≤ Rp p q := by
    rw [radius_eq_enorm]
    exact (le_abs_self _).trans (height_le_enorm (q.1-p,q.2.1,q.2.2))
  have hRn : 0 < Rp p q := lt_of_lt_of_le hy hyR
  have hsR : Rp p (q.1+(q.2.2/4)*z.1,q.2.1+(q.2.2/4)*z.2.1,
      q.2.2+(q.2.2/4)*z.2.2) ≤ (5/4)*Rp p q := by
    rw [radius_eq_enorm]
    have he : (q.1+q.2.2/4*z.1-p,q.2.1+q.2.2/4*z.2.1,q.2.2+q.2.2/4*z.2.2) =
        (q.1-p,q.2.1,q.2.2) + (q.2.2/4) • z := by ext <;> simp <;> ring
    rw [he]
    have hh := enorm_add (q.1-p,q.2.1,q.2.2) ((q.2.2/4) • z)
    rw [enorm_smul, abs_of_pos (by positivity : 0 < q.2.2/4), ← radius_eq_enorm] at hh
    nlinarith
  refine ⟨?_, ?_, hsR, ?_⟩ <;> nlinarith
end KWNamed454
