import GmSepAgree264
import GmLiteralReal271
import CubeOrthogonality1160
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
noncomputable section

namespace Input3SeparatedKernel

abbrev Lattice := Fin 3 → ℤ
abbrev Tangent := Fin 3 → ℝ

def coeff (i : Fin 5) (y s : ℝ) (n : Lattice) : M24 :=
  mult i (if s ≤ y then kPlus n y s else kMinus n y s) n y

def patch (i : Fin 5) (y s : ℝ) (j : Fin 3) (r : Tangent) : M24 :=
  (dj j r ^ 6)⁻¹ • F216 (Nat.iterate (diff j) 6 (coeff i y s)) r

def kernel (i : Fin 5) (y s : ℝ) (r : Tangent) : M24 :=
  if dj 0 r ≠ 0 then patch i y s 0 r
  else if dj 1 r ≠ 0 then patch i y s 1 r
  else if dj 2 r ≠ 0 then patch i y s 2 r
  else F216 (coeff i y s) r

theorem eq_F216 (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (r : Tangent) :
    kernel i y s r = F216 (coeff i y s) r :=
  GmSepAgree264.sep_agree264 i ((y, s), r) ⟨⟨hy, hy4, hs, hs4, hne⟩, Set.mem_univ _⟩

theorem ofReal_real_kernel (i : Fin 5) (y s : ℝ) (r : Tangent) (k l : Fin 24) :
    ((kernel i y s r k l).re : ℂ) = kernel i y s r k l := by
  exact congrFun (congrFun (GmLiteralReal271.literal_real271 i (y,s) r).2.2 k) l

theorem summable_coeff (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) :
    Summable (fun n => ‖coeff i y s n k l‖) := by
  let d := min (min y (4-y)) (min s (4-s))
  have hd : 0 < d := lt_min (lt_min hy (by linarith)) (lt_min hs (by linarith))
  have hdy : d ≤ y := (min_le_left _ _).trans (min_le_left _ _)
  have hdy4 : d ≤ 4-y := (min_le_left _ _).trans (min_le_right _ _)
  have hds : d ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hds4 : d ≤ 4-s := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D, κ, _, hκ, hB⟩ :=
    GmOffDiagonalValues215.all_lattice_offdiag_rows215 (d/2) |y-s| (by linarith)
      (by linarith) (abs_pos.mpr (sub_ne_zero.mpr hne))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) ((GmVertical252.exp_weight_summable252 κ hκ).mul_left D)
  let X := coeff i y s n
  have he : ‖X k l‖ ≤ GmAffineEntrySumNorm1301.N X := by
    apply le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (X k j)) (Finset.mem_univ l))
    exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun t _ => norm_nonneg (X j t))) (Finset.mem_univ k)
  exact he.trans (hB i y s (by linarith) (by linarith) (by linarith) (by linarith) le_rfl n).1

theorem phase_eq (r : Tangent) (n : Lattice) :
    ephase r n = CubeOrthogonality1160.phase 3 n r := by
  unfold ephase CubeOrthogonality1160.phase
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  push_cast
  ring

theorem phase_norm (r : Tangent) (n : Lattice) : ‖ephase r n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem entry_series (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) (r : Tangent) :
    HasSum (fun n => (1/216 : ℂ) * (ephase r n * coeff i y s n k l))
      (kernel i y s r k l) := by
  have hsum (a b : Fin 24) :
      Summable (fun n => ephase r n * coeff i y s n a b) := by
    refine Summable.of_norm_bounded _ (summable_coeff i hy hy4 hs hs4 hne a b) (fun n => ?_)
    rw [norm_mul, phase_norm, one_mul]
  have hM : Summable (fun n => ephase r n • coeff i y s n) :=
    Pi.summable.mpr (fun a => Pi.summable.mpr (hsum a))
  rw [eq_F216 i hy hy4 hs hs4 hne]
  exact ((Pi.hasSum.mp (Pi.hasSum.mp hM.hasSum k) l).mul_left (1/216 : ℂ))

end Input3SeparatedKernel
