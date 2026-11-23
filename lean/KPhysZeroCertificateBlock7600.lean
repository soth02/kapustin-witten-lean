import B074Sound
import CPhysZeroCertificateBlock7Part0600
import SPhysZeroCertificateBlock7Part0600
import CPhysZeroCertificateBlock7Part1600
import SPhysZeroCertificateBlock7Part1600
import CPhysZeroCertificateBlock7Part2600
import SPhysZeroCertificateBlock7Part2600
set_option autoImplicit false
open scoped BigOperators
namespace BZB
open B557 B074

theorem pos_zbg7 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Fin 8 → ℝ,
      0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, pev (pget P_zbg7 i j) t * x i * x j := by
  intro t h0 h12 x
  rcases le_total t (1 / 12) with h1 | h1
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i0 0 1 12 (by norm_num) (by norm_num)
      conv_zbg7i0 psd_zbg7i0 t (by push_cast; linarith [h0]) (by push_cast; linarith [h1]) x
  rcases le_total t (2 / 12) with h2 | h2
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i1 1 1 12 (by norm_num) (by norm_num)
      conv_zbg7i1 psd_zbg7i1 t (by push_cast; linarith [h1]) (by push_cast; linarith [h2]) x
  rcases le_total t (3 / 12) with h3 | h3
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i2 2 1 12 (by norm_num) (by norm_num)
      conv_zbg7i2 psd_zbg7i2 t (by push_cast; linarith [h2]) (by push_cast; linarith [h3]) x
  rcases le_total t (4 / 12) with h4 | h4
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i3 3 1 12 (by norm_num) (by norm_num)
      conv_zbg7i3 psd_zbg7i3 t (by push_cast; linarith [h3]) (by push_cast; linarith [h4]) x
  rcases le_total t (5 / 12) with h5 | h5
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i4 4 1 12 (by norm_num) (by norm_num)
      conv_zbg7i4 psd_zbg7i4 t (by push_cast; linarith [h4]) (by push_cast; linarith [h5]) x
  rcases le_total t (6 / 12) with h6 | h6
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i5 5 1 12 (by norm_num) (by norm_num)
      conv_zbg7i5 psd_zbg7i5 t (by push_cast; linarith [h5]) (by push_cast; linarith [h6]) x
  rcases le_total t (7 / 12) with h7 | h7
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i6 6 1 12 (by norm_num) (by norm_num)
      conv_zbg7i6 psd_zbg7i6 t (by push_cast; linarith [h6]) (by push_cast; linarith [h7]) x
  rcases le_total t (8 / 12) with h8 | h8
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i7 7 1 12 (by norm_num) (by norm_num)
      conv_zbg7i7 psd_zbg7i7 t (by push_cast; linarith [h7]) (by push_cast; linarith [h8]) x
  rcases le_total t (9 / 12) with h9 | h9
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i8 8 1 12 (by norm_num) (by norm_num)
      conv_zbg7i8 psd_zbg7i8 t (by push_cast; linarith [h8]) (by push_cast; linarith [h9]) x
  rcases le_total t (10 / 12) with h10 | h10
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i9 9 1 12 (by norm_num) (by norm_num)
      conv_zbg7i9 psd_zbg7i9 t (by push_cast; linarith [h9]) (by push_cast; linarith [h10]) x
  rcases le_total t (11 / 12) with h11 | h11
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i10 10 1 12 (by norm_num) (by norm_num)
      conv_zbg7i10 psd_zbg7i10 t (by push_cast; linarith [h10]) (by push_cast; linarith [h11]) x
  · exact interval_psdN 22 8 (by norm_num) P_zbg7 B_zbg7i11 11 1 12 (by norm_num) (by norm_num)
      conv_zbg7i11 psd_zbg7i11 t (by push_cast; linarith [h11]) (by push_cast; linarith [h12]) x

end BZB
