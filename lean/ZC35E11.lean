import ZC35Reduction
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
open CPhysZeroEncodedBlock3Matching180 CPhysZeroEncodedBlock3Algebra180
open CPhysZeroEncodedBlock3Products180

theorem entry_3_11 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 5 5) t =
      (1600 : ℝ) * physical t 33 33 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 5 5 = [221949, 0, 2937855, -3427650, 9065819, -25989750, 49713635, -58634700, 97122265, -9146700, -1228415, 110997600, -195128131, 103423800, -169455895, -21705300, 49039774, -64773300, 124382500, -27229950, 52451700, -3514050, 6829200] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).1
    (1 : Fin 4) (1 : Fin 4)
  change (100 : ℝ) * gram t 1 1 = B557.pev ([7164, 0, 103980, 0, -61816, 0, 307860, 0, 907640, 0, 307860, 0, -61816, 0, 103980, 0, 7164] : List ℤ) t at hg
  have hg' : gram t 1 1 = B557.pev ([7164, 0, 103980, 0, -61816, 0, 307860, 0, 907640, 0, 307860, 0, -61816, 0, 103980, 0, 7164] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [221949, 0, 2937855, -3427650, 9065819, -25989750, 49713635, -58634700, 97122265, -9146700, -1228415, 110997600, -195128131, 103423800, -169455895, -21705300, 49039774, -64773300, 124382500, -27229950, 52451700, -3514050, 6829200] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 1)) (Fin.natAdd 24 (ix 1))
  rw [owned_reduced_lower_entry]
  change B557.pev [221949, 0, 2937855, -3427650, 9065819, -25989750, 49713635, -58634700, 97122265, -9146700, -1228415, 110997600, -195128131, 103423800, -169455895, -21705300, 49039774, -64773300, 124382500, -27229950, 52451700, -3514050, 6829200] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 1 1 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p11.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p11.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring

theorem entry_5_11 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 5 5) t =
      (1600 : ℝ) * physical t 39 39 := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 5 5 = [221949, 0, 2937855, -3427650, 9065819, -25989750, 49713635, -58634700, 97122265, -9146700, -1228415, 110997600, -195128131, 103423800, -169455895, -21705300, 49039774, -64773300, 124382500, -27229950, 52451700, -3514050, 6829200] := by decide +kernel
  have hg := (CPhysZeroBlock35GramEvaluation192.literal_zero_block35_gram_evaluation t).2
    (1 : Fin 4) (1 : Fin 4)
  change (100 : ℝ) * gram t 5 5 = B557.pev ([7164, 0, 103980, 0, -61816, 0, 307860, 0, 907640, 0, 307860, 0, -61816, 0, 103980, 0, 7164] : List ℤ) t at hg
  have hg' : gram t 5 5 = B557.pev ([7164, 0, 103980, 0, -61816, 0, 307860, 0, 907640, 0, 307860, 0, -61816, 0, 103980, 0, 7164] : List ℤ) t / 100 := by linarith [hg]
  rw [hp, physical_eq_reduced t ht0 ht1]
  change B557.pev [221949, 0, 2937855, -3427650, 9065819, -25989750, 49713635, -58634700, 97122265, -9146700, -1228415, 110997600, -195128131, 103423800, -169455895, -21705300, 49039774, -64773300, 124382500, -27229950, 52451700, -3514050, 6829200] t = (1600 : ℝ) *
    reduced t (Fin.natAdd 24 (ix 5)) (Fin.natAdd 24 (ix 5))
  rw [owned_reduced_lower_entry]
  change B557.pev [221949, 0, 2937855, -3427650, 9065819, -25989750, 49713635, -58634700, 97122265, -9146700, -1228415, 110997600, -195128131, 103423800, -169455895, -21705300, 49039774, -64773300, 124382500, -27229950, 52451700, -3514050, 6829200] t = (1600 : ℝ) *
    ((((1-t)^2)⁻¹ * ((1-t) * (gram t 5 5 -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p11.derivative.eval t - CPhysZeroCorrectionBlock3PoleDivisibility165.p11.eval t)))) * (1-t))
  rw [hg']
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, Polynomial.derivative_mul]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroBlock35LowerMatching192
