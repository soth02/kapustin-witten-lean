import Input3AllPeriodModes

open GmOffDiagSym159 GmOffDiagJump166 Input3SeparatedKernel Input3CorrectedColumns
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem column_jump {L y : ℝ} (hL : 0<L) (hy : 0<y) (a : ℕ) (ha : a=1 ∨ a=2) :
    columns true L a y y - columns false L a y y = 1 := by
  have h := wronskian166 a ha (L*y) (mul_pos hL hy)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns,outer,sourceCovector,regular,decaying,Matrix.one_apply] <;>
    first | linear_combination -h | ring

theorem assemble_jump (n : Lattice) {L y : ℝ} (hL : 0<L) (hy : 0<y) (a : ℕ) (ha : a=1 ∨ a=2) :
    assemble n a (columns true L a y y) - assemble n a (columns false L a y y) =
      Ec (a:ℤ) + Ec (-(a:ℤ)) := by
  let U := columns true L a y y
  let V := columns false L a y y
  have h : U-V=1 := column_jump hL hy a ha
  change blk n a (U 0 0) (U 0 1) (U 1 0) (U 1 1) - blk n a (V 0 0) (V 0 1) (V 1 0) (V 1 1) = _
  rw [blk_sub166]
  change assemble n a (U-V)=_
  rw [h]
  simp [assemble,blk,Matrix.one_apply]

theorem jump (k : ℕ) (n : Lattice) (y : ℝ) (hy : 0<y) : branch true k n y y - branch false k n y y = 1 := by
  by_cases hn : n=0
  · subst n;simpa [branch] using jump159 y hy
  · let L := radius k n
    let B := fun up a => assemble n a (columns up L a y y)
    change (if n=0 then _ else B true 1+B true 2) - (if n=0 then _ else B false 1+B false 2)=1
    rw [if_neg hn,if_neg hn,show B true 1+B true 2-(B false 1+B false 2)=
      (B true 1-B false 1)+(B true 2-B false 2) by abel]
    have h₁ : B true 1-B false 1=Ec (1:ℤ)+Ec (-1) := assemble_jump n (radius_pos k hn) hy 1 (Or.inl rfl)
    have h₂ : B true 2-B false 2=Ec (2:ℤ)+Ec (-2) := assemble_jump n (radius_pos k hn) hy 2 (Or.inr rfl)
    rw [h₁,h₂,←Ec_sum]
    abel

end Input3AllPeriod
