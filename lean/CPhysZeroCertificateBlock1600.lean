import CPhysZeroConversionBlock1600
import CPhysZeroPsdBlock1600
import B074Sound
import DZBg1P
import DZBg1h0
import DZBg6P
import DZBg6h0
set_option autoImplicit false
open scoped BigOperators

namespace BZB
open B557 B074

theorem pos_zbg1 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Fin 4 → ℝ,
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, pev (pget P_zbg1 i j) t * x i * x j := by
  intro t h0 h12 x
  rcases le_total t (1 / 12) with h1 | h1
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i0 0 1 12 (by norm_num) (by norm_num)
      conv_zbg1i0 psd_zbg1i0 t (by push_cast; linarith [h0]) (by push_cast; linarith [h1]) x
  rcases le_total t (2 / 12) with h2 | h2
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i1 1 1 12 (by norm_num) (by norm_num)
      conv_zbg1i1 psd_zbg1i1 t (by push_cast; linarith [h1]) (by push_cast; linarith [h2]) x
  rcases le_total t (3 / 12) with h3 | h3
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i2 2 1 12 (by norm_num) (by norm_num)
      conv_zbg1i2 psd_zbg1i2 t (by push_cast; linarith [h2]) (by push_cast; linarith [h3]) x
  rcases le_total t (4 / 12) with h4 | h4
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i3 3 1 12 (by norm_num) (by norm_num)
      conv_zbg1i3 psd_zbg1i3 t (by push_cast; linarith [h3]) (by push_cast; linarith [h4]) x
  rcases le_total t (5 / 12) with h5 | h5
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i4 4 1 12 (by norm_num) (by norm_num)
      conv_zbg1i4 psd_zbg1i4 t (by push_cast; linarith [h4]) (by push_cast; linarith [h5]) x
  rcases le_total t (6 / 12) with h6 | h6
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i5 5 1 12 (by norm_num) (by norm_num)
      conv_zbg1i5 psd_zbg1i5 t (by push_cast; linarith [h5]) (by push_cast; linarith [h6]) x
  rcases le_total t (7 / 12) with h7 | h7
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i6 6 1 12 (by norm_num) (by norm_num)
      conv_zbg1i6 psd_zbg1i6 t (by push_cast; linarith [h6]) (by push_cast; linarith [h7]) x
  rcases le_total t (8 / 12) with h8 | h8
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i7 7 1 12 (by norm_num) (by norm_num)
      conv_zbg1i7 psd_zbg1i7 t (by push_cast; linarith [h7]) (by push_cast; linarith [h8]) x
  rcases le_total t (9 / 12) with h9 | h9
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i8 8 1 12 (by norm_num) (by norm_num)
      conv_zbg1i8 psd_zbg1i8 t (by push_cast; linarith [h8]) (by push_cast; linarith [h9]) x
  rcases le_total t (10 / 12) with h10 | h10
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i9 9 1 12 (by norm_num) (by norm_num)
      conv_zbg1i9 psd_zbg1i9 t (by push_cast; linarith [h9]) (by push_cast; linarith [h10]) x
  rcases le_total t (11 / 12) with h11 | h11
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i10 10 1 12 (by norm_num) (by norm_num)
      conv_zbg1i10 psd_zbg1i10 t (by push_cast; linarith [h10]) (by push_cast; linarith [h11]) x
  · exact interval_psdN 22 4 (by norm_num) P_zbg1 B_zbg1i11 11 1 12 (by norm_num) (by norm_num)
      conv_zbg1i11 psd_zbg1i11 t (by push_cast; linarith [h11]) (by push_cast; linarith [h12]) x


theorem conv_zbg6i0 : convN 22 4 P_zbg6 0 1 12 B_zbg6i0 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i0, B_zbg1i0] using conv_zbg1i0

theorem conv_zbg6i1 : convN 22 4 P_zbg6 1 1 12 B_zbg6i1 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i1, B_zbg1i1] using conv_zbg1i1

theorem conv_zbg6i2 : convN 22 4 P_zbg6 2 1 12 B_zbg6i2 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i2, B_zbg1i2] using conv_zbg1i2

theorem conv_zbg6i3 : convN 22 4 P_zbg6 3 1 12 B_zbg6i3 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i3, B_zbg1i3] using conv_zbg1i3

theorem conv_zbg6i4 : convN 22 4 P_zbg6 4 1 12 B_zbg6i4 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i4, B_zbg1i4] using conv_zbg1i4

theorem conv_zbg6i5 : convN 22 4 P_zbg6 5 1 12 B_zbg6i5 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i5, B_zbg1i5] using conv_zbg1i5

theorem conv_zbg6i6 : convN 22 4 P_zbg6 6 1 12 B_zbg6i6 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i6, B_zbg1i6] using conv_zbg1i6

theorem conv_zbg6i7 : convN 22 4 P_zbg6 7 1 12 B_zbg6i7 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i7, B_zbg1i7] using conv_zbg1i7

theorem conv_zbg6i8 : convN 22 4 P_zbg6 8 1 12 B_zbg6i8 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i8, B_zbg1i8] using conv_zbg1i8

theorem conv_zbg6i9 : convN 22 4 P_zbg6 9 1 12 B_zbg6i9 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i9, B_zbg1i9] using conv_zbg1i9

theorem conv_zbg6i10 : convN 22 4 P_zbg6 10 1 12 B_zbg6i10 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i10, B_zbg1i10] using conv_zbg1i10

theorem conv_zbg6i11 : convN 22 4 P_zbg6 11 1 12 B_zbg6i11 = true := by
  simpa only [P_zbg6, P_zbg1, B_zbg6i11, B_zbg1i11] using conv_zbg1i11

theorem psd_zbg6i0 : allPsd0 4 B_zbg6i0 = true := by
  simpa only [B_zbg6i0, B_zbg1i0] using psd_zbg1i0

theorem psd_zbg6i1 : allPsd0 4 B_zbg6i1 = true := by
  simpa only [B_zbg6i1, B_zbg1i1] using psd_zbg1i1

theorem psd_zbg6i2 : allPsd0 4 B_zbg6i2 = true := by
  simpa only [B_zbg6i2, B_zbg1i2] using psd_zbg1i2

theorem psd_zbg6i3 : allPsd0 4 B_zbg6i3 = true := by
  simpa only [B_zbg6i3, B_zbg1i3] using psd_zbg1i3

theorem psd_zbg6i4 : allPsd0 4 B_zbg6i4 = true := by
  simpa only [B_zbg6i4, B_zbg1i4] using psd_zbg1i4

theorem psd_zbg6i5 : allPsd0 4 B_zbg6i5 = true := by
  simpa only [B_zbg6i5, B_zbg1i5] using psd_zbg1i5

theorem psd_zbg6i6 : allPsd0 4 B_zbg6i6 = true := by
  simpa only [B_zbg6i6, B_zbg1i6] using psd_zbg1i6

theorem psd_zbg6i7 : allPsd0 4 B_zbg6i7 = true := by
  simpa only [B_zbg6i7, B_zbg1i7] using psd_zbg1i7

theorem psd_zbg6i8 : allPsd0 4 B_zbg6i8 = true := by
  simpa only [B_zbg6i8, B_zbg1i8] using psd_zbg1i8

theorem psd_zbg6i9 : allPsd0 4 B_zbg6i9 = true := by
  simpa only [B_zbg6i9, B_zbg1i9] using psd_zbg1i9

theorem psd_zbg6i10 : allPsd0 4 B_zbg6i10 = true := by
  simpa only [B_zbg6i10, B_zbg1i10] using psd_zbg1i10

theorem psd_zbg6i11 : allPsd0 4 B_zbg6i11 = true := by
  simpa only [B_zbg6i11, B_zbg1i11] using psd_zbg1i11

theorem pos_zbg6 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Fin 4 → ℝ,
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, pev (pget P_zbg6 i j) t * x i * x j := by
  simpa only [P_zbg6, P_zbg1] using pos_zbg1
end BZB
