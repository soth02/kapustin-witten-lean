import Input3KernelPairing

open MeasureTheory
open GmOffDiagSym159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section

namespace Input3CorrectedColumns

abbrev Column := Fin 2 → ℝ
abbrev Block := Matrix (Fin 2) (Fin 2) ℝ

def regular (a : ℕ) (v : ℝ) : Column := ![Rp a v, Rm a v]
def decaying (a : ℕ) (v : ℝ) : Column := ![Vp a v, Vm a v]
noncomputable def sourceCovector (v : Column) : Column := ![v 1, -v 0]
def outer (u v : Column) : Block := fun k l => u k * v l

def corrected (n : Lattice) (a : ℕ) (y s : ℝ) : Block :=
  let l := lam n
  let R := regular a
  let V := decaying a
  let half := if s ≤ y then outer (V (l*y)) (sourceCovector (R (l*s)))
              else outer (R (l*y)) (sourceCovector (V (l*s)))
  half - (Vp a (4*l) / Rp a (4*l)) • outer (R (l*y)) (sourceCovector (R (l*s)))

def assemble (n : Lattice) (a : ℕ) (B : Block) : M24 :=
  blk n a (B 0 0) (B 0 1) (B 1 0) (B 1 1)

theorem one_block (n : Lattice) (a : ℕ) (y s : ℝ) :
    assemble n a (corrected n a y s) =
      if s ≤ y then kPlusBlk n a y s else kMinusBlk n a y s := by
  by_cases h : s ≤ y <;> simp only [h, if_true, if_false, assemble, corrected,
    kPlusBlk, kMinusBlk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    outer, regular, decaying, sourceCovector, Matrix.cons_val_zero, Matrix.cons_val_one, qa] <;>
    ring_nf

/-- For a nonzero frequency this is the two corrected two-dimensional blocks,
assembled on the full fibre in the projector order of P1. -/
theorem recovered_nonzero (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24)
    (m : Lattice) (hm : m ≠ 0) :
    (∫ r in CubeOrthogonality1160.Q 3,
      (starRingEnd ℂ) (CubeOrthogonality1160.phase 3 m r) * kernel i y s r k l) =
      mult i (assemble m 1 (corrected m 1 y s) + assemble m 2 (corrected m 2 y s)) m y k l := by
  rw [Input3KernelPairing.fourier_recovery i hy hy4 hs hs4 hne, one_block, one_block]
  by_cases h : s ≤ y <;> simp [coeff, h, kPlus, kMinus, hm]

end Input3CorrectedColumns
