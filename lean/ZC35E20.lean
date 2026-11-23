import ZC35Reduction
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180

theorem entry_3_20 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 6 4) t =
      (1600 : ℝ) * physical t 34 32 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 6 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).1
    (2 : Fin 4) (0 : Fin 4)
  change (100 : ℝ) * gram t 2 0 = B557.pev ([] : List ℤ) t at hg
  have hg' : gram t 2 0 = B557.pev ([] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 2)) (Fin.natAdd 24 (ix 0))
  rw [owned_reduced_lower_entry]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 2 0 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*(0 : Polynomial ℝ).derivative.eval t - (0 : Polynomial ℝ).eval t)))) * (1 : ℝ))
  rw [hg']
  norm_num [B557.pev, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring

theorem entry_5_20 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 6 4) t =
      (1600 : ℝ) * physical t 40 38 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 6 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).2
    (2 : Fin 4) (0 : Fin 4)
  change (100 : ℝ) * gram t 6 4 = B557.pev ([] : List ℤ) t at hg
  have hg' : gram t 6 4 = B557.pev ([] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 6)) (Fin.natAdd 24 (ix 4))
  rw [owned_reduced_lower_entry]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 6 4 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*(0 : Polynomial ℝ).derivative.eval t - (0 : Polynomial ℝ).eval t)))) * (1 : ℝ))
  rw [hg']
  norm_num [B557.pev, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlock35LowerMatching192
