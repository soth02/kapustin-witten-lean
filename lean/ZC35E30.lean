import ZC35Reduction
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180

theorem entry_3_30 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 7 4) t =
      (1600 : ℝ) * physical t 35 32 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 7 4 = [-62325, -62325, -1030575, -99525, -1610000, 7369450, -20284975, 2440575, -12806425, -26181075, 89409075, 1348325, 34040625, 52256075, -157092125, 15410125, -74436750, -29567100, 81261000, -18024300, 55950075, -2739825, 8812800] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).1
    (3 : Fin 4) (0 : Fin 4)
  change (100 : ℝ) * gram t 3 0 = B557.pev ([-7200, 0, -86400, 0, 201600, 0, 86400, 0, -388800, 0, 86400, 0, 201600, 0, -86400, 0, -7200] : List ℤ) t at hg
  have hg' : gram t 3 0 = B557.pev ([-7200, 0, -86400, 0, 201600, 0, 86400, 0, -388800, 0, 86400, 0, 201600, 0, -86400, 0, -7200] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [-62325, -62325, -1030575, -99525, -1610000, 7369450, -20284975, 2440575, -12806425, -26181075, 89409075, 1348325, 34040625, 52256075, -157092125, 15410125, -74436750, -29567100, 81261000, -18024300, 55950075, -2739825, 8812800] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 3)) (Fin.natAdd 24 (ix 0))
  rw [owned_reduced_lower_entry]
  change B557.pev [-62325, -62325, -1030575, -99525, -1610000, 7369450, -20284975, 2440575, -12806425, -26181075, 89409075, 1348325, 34040625, 52256075, -157092125, 15410125, -74436750, -29567100, 81261000, -18024300, 55950075, -2739825, 8812800] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 3 0 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p03.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t)))) * (1 : ℝ))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring

theorem entry_5_30 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 7 4) t =
      (1600 : ℝ) * physical t 41 38 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 7 4 = [-62325, -62325, -1030575, -99525, -1610000, 7369450, -20284975, 2440575, -12806425, -26181075, 89409075, 1348325, 34040625, 52256075, -157092125, 15410125, -74436750, -29567100, 81261000, -18024300, 55950075, -2739825, 8812800] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).2
    (3 : Fin 4) (0 : Fin 4)
  change (100 : ℝ) * gram t 7 4 = B557.pev ([-7200, 0, -86400, 0, 201600, 0, 86400, 0, -388800, 0, 86400, 0, 201600, 0, -86400, 0, -7200] : List ℤ) t at hg
  have hg' : gram t 7 4 = B557.pev ([-7200, 0, -86400, 0, 201600, 0, 86400, 0, -388800, 0, 86400, 0, 201600, 0, -86400, 0, -7200] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [-62325, -62325, -1030575, -99525, -1610000, 7369450, -20284975, 2440575, -12806425, -26181075, 89409075, 1348325, 34040625, 52256075, -157092125, 15410125, -74436750, -29567100, 81261000, -18024300, 55950075, -2739825, 8812800] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 7)) (Fin.natAdd 24 (ix 4))
  rw [owned_reduced_lower_entry]
  change B557.pev [-62325, -62325, -1030575, -99525, -1610000, 7369450, -20284975, 2440575, -12806425, -26181075, 89409075, 1348325, 34040625, 52256075, -157092125, 15410125, -74436750, -29567100, 81261000, -18024300, 55950075, -2739825, 8812800] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 7 4 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p03.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t)))) * (1 : ℝ))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlock35LowerMatching192
