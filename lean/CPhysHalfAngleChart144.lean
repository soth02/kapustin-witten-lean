import CPhysData
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
namespace CPhysHalfAngleChart144
open KWCPhys363

theorem half_angle_chart
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    let r : ℝ := 1 + t ^ 2
    let b : ℝ := 1 - t ^ 2
    let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3
    let h : ℝ := 2 * t / r
    0 < h ∧ h < 1 ∧
      p h = b ^ 2 / r ^ 2 ∧ s h = b / r ∧
      q h = k / (3 * r ^ 2) ∧ a h = -6 * b ^ 2 / k ∧
      0 < 4 * t ^ 2 * k ^ 2 * r ^ 18 ∧
      0 < 4 * t ^ 2 * b ^ 2 * k ^ 2 ∧
      0 < 9 * r ^ 8 * h ^ 2 * p h * q h ^ 2 := by
  dsimp only
  have hr : 0 < 1 + t ^ 2 := by positivity
  have hrn : 1 + t ^ 2 ≠ 0 := ne_of_gt hr
  have hb : 0 < 1 - t ^ 2 := by nlinarith
  have hk : 0 < 3 * t ^ 4 + 10 * t ^ 2 + 3 := by positivity
  have hkn : 3 * t ^ 4 + 10 * t ^ 2 + 3 ≠ 0 := ne_of_gt hk
  have hh0 : 0 < 2 * t / (1 + t ^ 2) := by positivity
  have hh1 : 2 * t / (1 + t ^ 2) < 1 := by
    apply (div_lt_one hr).2
    nlinarith [sq_pos_of_pos (sub_pos.mpr ht1)]
  have hp : p (2 * t / (1 + t ^ 2)) = (1 - t ^ 2) ^ 2 / (1 + t ^ 2) ^ 2 := by
    unfold p
    field_simp
    <;> ring
  have hs : s (2 * t / (1 + t ^ 2)) = (1 - t ^ 2) / (1 + t ^ 2) := by
    unfold s
    rw [hp]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    field_simp
  have hq : q (2 * t / (1 + t ^ 2)) =
      (3 * t ^ 4 + 10 * t ^ 2 + 3) / (3 * (1 + t ^ 2) ^ 2) := by
    unfold q
    field_simp
    <;> ring
  have ha : a (2 * t / (1 + t ^ 2)) =
      -6 * (1 - t ^ 2) ^ 2 / (3 * t ^ 4 + 10 * t ^ 2 + 3) := by
    unfold a
    rw [hp, hq]
    field_simp
    <;> ring
  refine ⟨hh0, hh1, hp, hs, hq, ha, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · rw [hp, hq]
    positivity

theorem half_angle_hasDerivAt
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun u : ℝ => 2 * u / (1 + u ^ 2))
      (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) t ∧
      0 < 2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2 := by
  have hr : 0 < 1 + t ^ 2 := by positivity
  have hb : 0 < 1 - t ^ 2 := by nlinarith
  constructor
  · convert ((hasDerivAt_id t).const_mul 2).div
      (((hasDerivAt_id t).pow 2).const_add 1) (ne_of_gt hr) using 1 <;> dsimp <;> ring
  · positivity

theorem half_angle_inverse
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let t : ℝ := h / (1 + s h)
    0 < t ∧ t < 1 ∧ 2 * t / (1 + t ^ 2) = h := by
  dsimp only
  have hp : 0 < p h := by unfold p; nlinarith
  have hs : 0 < s h := Real.sqrt_pos.2 hp
  have hs2 : s h ^ 2 = 1 - h ^ 2 := by
    exact Real.sq_sqrt (le_of_lt hp)
  have hd : 0 < 1 + s h := by linarith
  have hdn : 1 + s h ≠ 0 := ne_of_gt hd
  have ht0 : 0 < h / (1 + s h) := div_pos hh0 hd
  have ht1 : h / (1 + s h) < 1 := (div_lt_one hd).2 (by linarith)
  refine ⟨ht0, ht1, ?_⟩
  have he : 1 + (h / (1 + s h)) ^ 2 ≠ 0 := by positivity
  apply (div_eq_iff he).2
  field_simp [hdn]
  linear_combination -h * (1 + s h) * hs2

end CPhysHalfAngleChart144
