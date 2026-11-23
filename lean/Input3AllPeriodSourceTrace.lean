import Input3AllPeriodLower
import Input3SourceTop

open Set Filter GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns
open Input3SourceHeight (Ec_positive_matrix)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem row_top (a : ℕ) (ha : a=1 ∨ a=2) {L : ℝ} (hL : 0<L) (y : ℝ) (u : Fin 2) :
    columns false L a y 4 u 1=0 := by
  simp only [columns,Bool.false_eq_true,if_false,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,outer,
    sourceCovector,Matrix.cons_val_one,regular,decaying,Matrix.cons_val_zero]
  linear_combination (![Rp a (L*y), Rm a (L*y)] u) * (correction a ha hL)

theorem block_right_top (n : Lattice) (a : ℕ) (ha : a=1 ∨ a=2) {L : ℝ} (hL : 0<L) (y : ℝ) :
    assemble n a (columns false L a y 4) * cR KWXprimeU0.PiCoord = assemble n a (columns false L a y 4) := by
  have he := Ec_positive_matrix a ha
  have hT : (Tn n * Ec a) * cR KWXprimeU0.PiCoord = Tn n * Ec a := by rw [mul_assoc,he]
  simp only [assemble,blk,row_top a ha hL,Complex.ofReal_zero,zero_smul,add_zero,
    add_mul,Matrix.smul_mul,he,hT]

theorem right_top (k : ℕ) (n : Lattice) (y : ℝ) :
    branch false k n y 4 * cR KWXprimeU0.PiCoord = branch false k n y 4 := by
  by_cases hn : n=0
  · subst n;simpa only [branch,if_pos rfl,Bool.false_eq_true,if_false] using (Input3SourceHeight.kMinus_top 0 y).symm
  · simp only [branch,if_neg hn,add_mul,block_right_top n 1 (Or.inl rfl) (radius_pos k hn),block_right_top n 2 (Or.inr rfl) (radius_pos k hn)]

theorem source_col_lower (a : ℕ) (L : ℝ) (hL : 0<L) (y : ℝ) (u v : Fin 2) :
    Tendsto (fun s => columns true L a y s u v) (𝓝[>] 0) (𝓝 0) := by
  have cv : Tendsto (fun s => sourceCovector (regular a (L*s)) v) (𝓝[>] 0) (𝓝 0) := by
    fin_cases v
    · exact regular_lower a L hL 1
    · simpa only [sourceCovector,Matrix.cons_val_one,neg_zero] using (regular_lower a L hL 0).neg
  have h1 := cv.const_mul (decaying a (L*y) u)
  have h2 := (cv.const_mul (regular a (L*y) u)).const_mul (qa a L)
  simpa only [columns,if_true,Matrix.sub_apply,outer,Matrix.smul_apply,smul_eq_mul,mul_zero,sub_zero] using h1.sub h2

theorem source_block_lower (n : Lattice) (a : ℕ) (L : ℝ) (hL : 0<L) (y : ℝ) (u v : Fin 24) :
    Tendsto (fun s => assemble n a (columns true L a y s) u v) (𝓝[>] 0) (𝓝 0) := by
  have h (i j : Fin 2) := Complex.continuous_ofReal.continuousAt.tendsto.comp (source_col_lower a L hL y i j)
  have h₀ := (h 0 0).mul_const (Ec a u v)
  have h₁ := (h 0 1).mul_const ((Ec a * Tn n) u v)
  have h₂ := (h 1 0).mul_const ((Tn n * Ec a) u v)
  have h₃ := (h 1 1).mul_const (Ec (-(a:ℤ)) u v)
  simpa only [assemble,blk,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_def,
    Complex.ofReal_zero,zero_mul,add_zero] using ((h₀.add h₁).add h₂).add h₃

theorem source_lower (k : ℕ) (n : Lattice) (y : ℝ) (u v : Fin 24) :
    Tendsto (fun s => branch true k n y s u v) (𝓝[>] 0) (𝓝 0) := by
  by_cases hn : n=0
  · subst n
    have hf : Continuous (fun s : ℝ => kPlus 0 y s u v) := by
      simp only [kPlus_zero,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      fun_prop
    simpa only [branch,if_pos rfl,if_true,kPlus_zero,zero_div,Complex.ofReal_zero,
      zero_smul,zero_pow (by decide : 2≠0),add_zero,Matrix.zero_apply] using
      hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
  · simpa only [branch,if_neg hn,Matrix.add_apply,add_zero] using
      (source_block_lower n 1 _ (radius_pos k hn) y u v).add (source_block_lower n 2 _ (radius_pos k hn) y u v)

end Input3AllPeriod
