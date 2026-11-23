/- h088/273/ZB35 (job mw43-zb35273-641-0b81bb): ordinary reviewed adoption of the frozen degree-22 zero
   certificate (cert sha256 79c990a5130448084c713e2933b9784ece59cd49c12fce2f0988b1036561b89e) for blocks 3
   and 5. No new certificate is discovered and no data definition is edited.
   * Block 3: the 24 table checks by `decide +kernel` (kernel reduction, no native_decide) on the unchanged
     encoded tables DZBg3P / DZBg3h0..h2 with N = 22, n = 8, U = i, W = 1, D = 12; then pos_zbg3 by the
     accepted B074.interval_psdN on the twelve closed intervals [i/12, (i+1)/12] (eleven le_total splits).
   * Block 5: the frozen DZBg5 definitions are literally the block-3 data under other names; the equalities
     P_zbg5 = P_zbg3 and B_zbg5i<k> = B_zbg3i<k> are checked by `rfl` below (named lemmas), and the 25 block-5
     exports follow from the block-3 terms. No second certificate is computed.
   Imports: accepted B074Sound (unit074-s142-559-c63dbc) and the definition-only DZB modules (oneshot-zb);
   no oneshot/scout C/S/K proof module is imported. -/
import B074Sound
import DZBg3P
import DZBg5P
import DZBg3h0
import DZBg3h1
import DZBg3h2
import DZBg5h0
import DZBg5h1
import DZBg5h2
set_option autoImplicit false
open scoped BigOperators
namespace BZB
open B557 B074
theorem conv_zbg3i0 : convN 22 8 P_zbg3 0 1 12 B_zbg3i0 = true := by
  decide +kernel
theorem conv_zbg3i1 : convN 22 8 P_zbg3 1 1 12 B_zbg3i1 = true := by
  decide +kernel
theorem conv_zbg3i2 : convN 22 8 P_zbg3 2 1 12 B_zbg3i2 = true := by
  decide +kernel
theorem conv_zbg3i3 : convN 22 8 P_zbg3 3 1 12 B_zbg3i3 = true := by
  decide +kernel
theorem conv_zbg3i4 : convN 22 8 P_zbg3 4 1 12 B_zbg3i4 = true := by
  decide +kernel
theorem conv_zbg3i5 : convN 22 8 P_zbg3 5 1 12 B_zbg3i5 = true := by
  decide +kernel
theorem conv_zbg3i6 : convN 22 8 P_zbg3 6 1 12 B_zbg3i6 = true := by
  decide +kernel
theorem conv_zbg3i7 : convN 22 8 P_zbg3 7 1 12 B_zbg3i7 = true := by
  decide +kernel
theorem conv_zbg3i8 : convN 22 8 P_zbg3 8 1 12 B_zbg3i8 = true := by
  decide +kernel
theorem conv_zbg3i9 : convN 22 8 P_zbg3 9 1 12 B_zbg3i9 = true := by
  decide +kernel
theorem conv_zbg3i10 : convN 22 8 P_zbg3 10 1 12 B_zbg3i10 = true := by
  decide +kernel
theorem conv_zbg3i11 : convN 22 8 P_zbg3 11 1 12 B_zbg3i11 = true := by
  decide +kernel
theorem psd_zbg3i0 : allPsd0 8 B_zbg3i0 = true := by
  decide +kernel
theorem psd_zbg3i1 : allPsd0 8 B_zbg3i1 = true := by
  decide +kernel
theorem psd_zbg3i2 : allPsd0 8 B_zbg3i2 = true := by
  decide +kernel
theorem psd_zbg3i3 : allPsd0 8 B_zbg3i3 = true := by
  decide +kernel
theorem psd_zbg3i4 : allPsd0 8 B_zbg3i4 = true := by
  decide +kernel
theorem psd_zbg3i5 : allPsd0 8 B_zbg3i5 = true := by
  decide +kernel
theorem psd_zbg3i6 : allPsd0 8 B_zbg3i6 = true := by
  decide +kernel
theorem psd_zbg3i7 : allPsd0 8 B_zbg3i7 = true := by
  decide +kernel
theorem psd_zbg3i8 : allPsd0 8 B_zbg3i8 = true := by
  decide +kernel
theorem psd_zbg3i9 : allPsd0 8 B_zbg3i9 = true := by
  decide +kernel
theorem psd_zbg3i10 : allPsd0 8 B_zbg3i10 = true := by
  decide +kernel
theorem psd_zbg3i11 : allPsd0 8 B_zbg3i11 = true := by
  decide +kernel
theorem pos_zbg3 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Fin 8 → ℝ,
      0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, pev (pget P_zbg3 i j) t * x i * x j := by
  intro t h0 h12 x
  rcases le_total t (1 / 12) with h1 | h1
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i0 0 1 12 (by norm_num) (by norm_num)
      conv_zbg3i0 psd_zbg3i0 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (2 / 12) with h2 | h2
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i1 1 1 12 (by norm_num) (by norm_num)
      conv_zbg3i1 psd_zbg3i1 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (3 / 12) with h3 | h3
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i2 2 1 12 (by norm_num) (by norm_num)
      conv_zbg3i2 psd_zbg3i2 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (4 / 12) with h4 | h4
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i3 3 1 12 (by norm_num) (by norm_num)
      conv_zbg3i3 psd_zbg3i3 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (5 / 12) with h5 | h5
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i4 4 1 12 (by norm_num) (by norm_num)
      conv_zbg3i4 psd_zbg3i4 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (6 / 12) with h6 | h6
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i5 5 1 12 (by norm_num) (by norm_num)
      conv_zbg3i5 psd_zbg3i5 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (7 / 12) with h7 | h7
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i6 6 1 12 (by norm_num) (by norm_num)
      conv_zbg3i6 psd_zbg3i6 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (8 / 12) with h8 | h8
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i7 7 1 12 (by norm_num) (by norm_num)
      conv_zbg3i7 psd_zbg3i7 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (9 / 12) with h9 | h9
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i8 8 1 12 (by norm_num) (by norm_num)
      conv_zbg3i8 psd_zbg3i8 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (10 / 12) with h10 | h10
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i9 9 1 12 (by norm_num) (by norm_num)
      conv_zbg3i9 psd_zbg3i9 t (by push_cast; linarith) (by push_cast; linarith) x
  rcases le_total t (11 / 12) with h11 | h11
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i10 10 1 12 (by norm_num) (by norm_num)
      conv_zbg3i10 psd_zbg3i10 t (by push_cast; linarith) (by push_cast; linarith) x
  · exact interval_psdN 22 8 (by norm_num) P_zbg3 B_zbg3i11 11 1 12 (by norm_num) (by norm_num)
      conv_zbg3i11 psd_zbg3i11 t (by push_cast; linarith) (by push_cast; linarith) x

/-! Literal definition equalities of the frozen block-5 data with the block-3 data (checked by `rfl`). -/
theorem P_zbg5_eq_P_zbg3 : P_zbg5 = P_zbg3 := rfl
theorem B_zbg5i0_eq : B_zbg5i0 = B_zbg3i0 := rfl
theorem B_zbg5i1_eq : B_zbg5i1 = B_zbg3i1 := rfl
theorem B_zbg5i2_eq : B_zbg5i2 = B_zbg3i2 := rfl
theorem B_zbg5i3_eq : B_zbg5i3 = B_zbg3i3 := rfl
theorem B_zbg5i4_eq : B_zbg5i4 = B_zbg3i4 := rfl
theorem B_zbg5i5_eq : B_zbg5i5 = B_zbg3i5 := rfl
theorem B_zbg5i6_eq : B_zbg5i6 = B_zbg3i6 := rfl
theorem B_zbg5i7_eq : B_zbg5i7 = B_zbg3i7 := rfl
theorem B_zbg5i8_eq : B_zbg5i8 = B_zbg3i8 := rfl
theorem B_zbg5i9_eq : B_zbg5i9 = B_zbg3i9 := rfl
theorem B_zbg5i10_eq : B_zbg5i10 = B_zbg3i10 := rfl
theorem B_zbg5i11_eq : B_zbg5i11 = B_zbg3i11 := rfl

theorem conv_zbg5i0 : convN 22 8 P_zbg5 0 1 12 B_zbg5i0 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i0_eq]; exact conv_zbg3i0
theorem conv_zbg5i1 : convN 22 8 P_zbg5 1 1 12 B_zbg5i1 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i1_eq]; exact conv_zbg3i1
theorem conv_zbg5i2 : convN 22 8 P_zbg5 2 1 12 B_zbg5i2 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i2_eq]; exact conv_zbg3i2
theorem conv_zbg5i3 : convN 22 8 P_zbg5 3 1 12 B_zbg5i3 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i3_eq]; exact conv_zbg3i3
theorem conv_zbg5i4 : convN 22 8 P_zbg5 4 1 12 B_zbg5i4 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i4_eq]; exact conv_zbg3i4
theorem conv_zbg5i5 : convN 22 8 P_zbg5 5 1 12 B_zbg5i5 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i5_eq]; exact conv_zbg3i5
theorem conv_zbg5i6 : convN 22 8 P_zbg5 6 1 12 B_zbg5i6 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i6_eq]; exact conv_zbg3i6
theorem conv_zbg5i7 : convN 22 8 P_zbg5 7 1 12 B_zbg5i7 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i7_eq]; exact conv_zbg3i7
theorem conv_zbg5i8 : convN 22 8 P_zbg5 8 1 12 B_zbg5i8 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i8_eq]; exact conv_zbg3i8
theorem conv_zbg5i9 : convN 22 8 P_zbg5 9 1 12 B_zbg5i9 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i9_eq]; exact conv_zbg3i9
theorem conv_zbg5i10 : convN 22 8 P_zbg5 10 1 12 B_zbg5i10 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i10_eq]; exact conv_zbg3i10
theorem conv_zbg5i11 : convN 22 8 P_zbg5 11 1 12 B_zbg5i11 = true := by
  rw [P_zbg5_eq_P_zbg3, B_zbg5i11_eq]; exact conv_zbg3i11
theorem psd_zbg5i0 : allPsd0 8 B_zbg5i0 = true := by
  rw [B_zbg5i0_eq]; exact psd_zbg3i0
theorem psd_zbg5i1 : allPsd0 8 B_zbg5i1 = true := by
  rw [B_zbg5i1_eq]; exact psd_zbg3i1
theorem psd_zbg5i2 : allPsd0 8 B_zbg5i2 = true := by
  rw [B_zbg5i2_eq]; exact psd_zbg3i2
theorem psd_zbg5i3 : allPsd0 8 B_zbg5i3 = true := by
  rw [B_zbg5i3_eq]; exact psd_zbg3i3
theorem psd_zbg5i4 : allPsd0 8 B_zbg5i4 = true := by
  rw [B_zbg5i4_eq]; exact psd_zbg3i4
theorem psd_zbg5i5 : allPsd0 8 B_zbg5i5 = true := by
  rw [B_zbg5i5_eq]; exact psd_zbg3i5
theorem psd_zbg5i6 : allPsd0 8 B_zbg5i6 = true := by
  rw [B_zbg5i6_eq]; exact psd_zbg3i6
theorem psd_zbg5i7 : allPsd0 8 B_zbg5i7 = true := by
  rw [B_zbg5i7_eq]; exact psd_zbg3i7
theorem psd_zbg5i8 : allPsd0 8 B_zbg5i8 = true := by
  rw [B_zbg5i8_eq]; exact psd_zbg3i8
theorem psd_zbg5i9 : allPsd0 8 B_zbg5i9 = true := by
  rw [B_zbg5i9_eq]; exact psd_zbg3i9
theorem psd_zbg5i10 : allPsd0 8 B_zbg5i10 = true := by
  rw [B_zbg5i10_eq]; exact psd_zbg3i10
theorem psd_zbg5i11 : allPsd0 8 B_zbg5i11 = true := by
  rw [B_zbg5i11_eq]; exact psd_zbg3i11
theorem pos_zbg5 :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Fin 8 → ℝ,
      0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, pev (pget P_zbg5 i j) t * x i * x j := by
  rw [P_zbg5_eq_P_zbg3]; exact pos_zbg3
end BZB
