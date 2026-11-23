import B074Sound
import CPhysZeroConversionBlock2600
import CPhysZeroPSDBlock2600
import DZBg4P
import DZBg4h0
set_option autoImplicit false
open scoped BigOperators
namespace BZB
open B557 B074
theorem pos_zbg2 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Fin 4 → ℝ,
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, pev (pget P_zbg2 i j) t * x i * x j := by
  intro t h0 h12 x
  rcases le_total t (1 / 12) with h1 | h1
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i0 0 1 12 (by norm_num) (by norm_num)
      conv_zbg2i0 psd_zbg2i0 t (by push_cast; linarith [h0]) (by push_cast; linarith [h1]) x
  rcases le_total t (2 / 12) with h2 | h2
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i1 1 1 12 (by norm_num) (by norm_num)
      conv_zbg2i1 psd_zbg2i1 t (by push_cast; linarith [h1]) (by push_cast; linarith [h2]) x
  rcases le_total t (3 / 12) with h3 | h3
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i2 2 1 12 (by norm_num) (by norm_num)
      conv_zbg2i2 psd_zbg2i2 t (by push_cast; linarith [h2]) (by push_cast; linarith [h3]) x
  rcases le_total t (4 / 12) with h4 | h4
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i3 3 1 12 (by norm_num) (by norm_num)
      conv_zbg2i3 psd_zbg2i3 t (by push_cast; linarith [h3]) (by push_cast; linarith [h4]) x
  rcases le_total t (5 / 12) with h5 | h5
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i4 4 1 12 (by norm_num) (by norm_num)
      conv_zbg2i4 psd_zbg2i4 t (by push_cast; linarith [h4]) (by push_cast; linarith [h5]) x
  rcases le_total t (6 / 12) with h6 | h6
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i5 5 1 12 (by norm_num) (by norm_num)
      conv_zbg2i5 psd_zbg2i5 t (by push_cast; linarith [h5]) (by push_cast; linarith [h6]) x
  rcases le_total t (7 / 12) with h7 | h7
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i6 6 1 12 (by norm_num) (by norm_num)
      conv_zbg2i6 psd_zbg2i6 t (by push_cast; linarith [h6]) (by push_cast; linarith [h7]) x
  rcases le_total t (8 / 12) with h8 | h8
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i7 7 1 12 (by norm_num) (by norm_num)
      conv_zbg2i7 psd_zbg2i7 t (by push_cast; linarith [h7]) (by push_cast; linarith [h8]) x
  rcases le_total t (9 / 12) with h9 | h9
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i8 8 1 12 (by norm_num) (by norm_num)
      conv_zbg2i8 psd_zbg2i8 t (by push_cast; linarith [h8]) (by push_cast; linarith [h9]) x
  rcases le_total t (10 / 12) with h10 | h10
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i9 9 1 12 (by norm_num) (by norm_num)
      conv_zbg2i9 psd_zbg2i9 t (by push_cast; linarith [h9]) (by push_cast; linarith [h10]) x
  rcases le_total t (11 / 12) with h11 | h11
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i10 10 1 12 (by norm_num) (by norm_num)
      conv_zbg2i10 psd_zbg2i10 t (by push_cast; linarith [h10]) (by push_cast; linarith [h11]) x
  · exact interval_psdN 22 4 (by norm_num) P_zbg2 B_zbg2i11 11 1 12 (by norm_num) (by norm_num)
      conv_zbg2i11 psd_zbg2i11 t (by push_cast; linarith [h11]) (by push_cast; linarith [h12]) x

theorem conv_zbg4i0 : convN 22 4 P_zbg4 0 1 12 B_zbg4i0 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i0, B_zbg2i0] using conv_zbg2i0

theorem conv_zbg4i1 : convN 22 4 P_zbg4 1 1 12 B_zbg4i1 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i1, B_zbg2i1] using conv_zbg2i1

theorem conv_zbg4i2 : convN 22 4 P_zbg4 2 1 12 B_zbg4i2 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i2, B_zbg2i2] using conv_zbg2i2

theorem conv_zbg4i3 : convN 22 4 P_zbg4 3 1 12 B_zbg4i3 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i3, B_zbg2i3] using conv_zbg2i3

theorem conv_zbg4i4 : convN 22 4 P_zbg4 4 1 12 B_zbg4i4 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i4, B_zbg2i4] using conv_zbg2i4

theorem conv_zbg4i5 : convN 22 4 P_zbg4 5 1 12 B_zbg4i5 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i5, B_zbg2i5] using conv_zbg2i5

theorem conv_zbg4i6 : convN 22 4 P_zbg4 6 1 12 B_zbg4i6 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i6, B_zbg2i6] using conv_zbg2i6

theorem conv_zbg4i7 : convN 22 4 P_zbg4 7 1 12 B_zbg4i7 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i7, B_zbg2i7] using conv_zbg2i7

theorem conv_zbg4i8 : convN 22 4 P_zbg4 8 1 12 B_zbg4i8 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i8, B_zbg2i8] using conv_zbg2i8

theorem conv_zbg4i9 : convN 22 4 P_zbg4 9 1 12 B_zbg4i9 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i9, B_zbg2i9] using conv_zbg2i9

theorem conv_zbg4i10 : convN 22 4 P_zbg4 10 1 12 B_zbg4i10 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i10, B_zbg2i10] using conv_zbg2i10

theorem conv_zbg4i11 : convN 22 4 P_zbg4 11 1 12 B_zbg4i11 = true := by
  simpa only [P_zbg4, P_zbg2, B_zbg4i11, B_zbg2i11] using conv_zbg2i11

theorem psd_zbg4i0 : allPsd0 4 B_zbg4i0 = true := by
  simpa only [B_zbg4i0, B_zbg2i0] using psd_zbg2i0

theorem psd_zbg4i1 : allPsd0 4 B_zbg4i1 = true := by
  simpa only [B_zbg4i1, B_zbg2i1] using psd_zbg2i1

theorem psd_zbg4i2 : allPsd0 4 B_zbg4i2 = true := by
  simpa only [B_zbg4i2, B_zbg2i2] using psd_zbg2i2

theorem psd_zbg4i3 : allPsd0 4 B_zbg4i3 = true := by
  simpa only [B_zbg4i3, B_zbg2i3] using psd_zbg2i3

theorem psd_zbg4i4 : allPsd0 4 B_zbg4i4 = true := by
  simpa only [B_zbg4i4, B_zbg2i4] using psd_zbg2i4

theorem psd_zbg4i5 : allPsd0 4 B_zbg4i5 = true := by
  simpa only [B_zbg4i5, B_zbg2i5] using psd_zbg2i5

theorem psd_zbg4i6 : allPsd0 4 B_zbg4i6 = true := by
  simpa only [B_zbg4i6, B_zbg2i6] using psd_zbg2i6

theorem psd_zbg4i7 : allPsd0 4 B_zbg4i7 = true := by
  simpa only [B_zbg4i7, B_zbg2i7] using psd_zbg2i7

theorem psd_zbg4i8 : allPsd0 4 B_zbg4i8 = true := by
  simpa only [B_zbg4i8, B_zbg2i8] using psd_zbg2i8

theorem psd_zbg4i9 : allPsd0 4 B_zbg4i9 = true := by
  simpa only [B_zbg4i9, B_zbg2i9] using psd_zbg2i9

theorem psd_zbg4i10 : allPsd0 4 B_zbg4i10 = true := by
  simpa only [B_zbg4i10, B_zbg2i10] using psd_zbg2i10

theorem psd_zbg4i11 : allPsd0 4 B_zbg4i11 = true := by
  simpa only [B_zbg4i11, B_zbg2i11] using psd_zbg2i11

theorem pos_zbg4 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Fin 4 → ℝ,
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, pev (pget P_zbg4 i j) t * x i * x j := by
  simpa only [P_zbg4, P_zbg2] using pos_zbg2
end BZB
