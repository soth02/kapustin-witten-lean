import CPhysData

set_option autoImplicit false
open scoped BigOperators
namespace CPhysSphericalFrameSplit113
theorem spherical_frame_orthogonal_split
    (w : Fin 3 → ℝ) (h c sn s : ℝ) (hs : 0 < s) (hs2 : s ^ 2 = 1 - h ^ 2)
    (hcs : c ^ 2 + sn ^ 2 = 1) :
    ∑ i : Fin 3, (w i) ^ 2 =
      (w 0 * (s * c) + w 1 * (s * sn) + w 2 * h) ^ 2 +
      (1 - h ^ 2) * (w 0 * (-h * c / s) + w 1 * (-h * sn / s) + w 2) ^ 2 +
      (w 0 * (-s * sn) + w 1 * (s * c)) ^ 2 / (1 - h ^ 2) := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hunit : s ^ 2 + h ^ 2 = 1 := by linarith
  have hrotate :
      (w 0 * c + w 1 * sn) ^ 2 + (-w 0 * sn + w 1 * c) ^ 2 =
        (w 0) ^ 2 + (w 1) ^ 2 := by
    linear_combination ((w 0) ^ 2 + (w 1) ^ 2) * hcs
  have htilt :
      (s * (w 0 * c + w 1 * sn) + h * w 2) ^ 2 +
        (-h * (w 0 * c + w 1 * sn) + s * w 2) ^ 2 =
        (w 0 * c + w 1 * sn) ^ 2 + (w 2) ^ 2 := by
    linear_combination ((w 0 * c + w 1 * sn) ^ 2 + (w 2) ^ 2) * hunit
  rw [Fin.sum_univ_three, ← hs2]
  calc
    (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 =
        (s * (w 0 * c + w 1 * sn) + h * w 2) ^ 2 +
        (-h * (w 0 * c + w 1 * sn) + s * w 2) ^ 2 +
        (-w 0 * sn + w 1 * c) ^ 2 := by
      rw [htilt]
      linear_combination -hrotate
    _ = _ := by
      field_simp
      <;> ring
end CPhysSphericalFrameSplit113
