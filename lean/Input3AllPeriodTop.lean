import Input3AllPeriodModes
import Input3SourceTop
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns
open Input3SourceHeight Input3FibreODE
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem regular_pos (a : ℕ) (ha : a=1 ∨ a=2) {v : ℝ} (hv : 0<v) : 0<Rp a v := by
  rcases ha with rfl | rfl
  · exact Real.sinh_pos_iff.mpr hv
  · let F := fun t : ℝ => t*Real.cosh t - Real.sinh t
    have hd (t : ℝ) : HasDerivAt F (t*Real.sinh t) t := by
      exact (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
    have hm : StrictMonoOn F (Ici (0:ℝ)) := strictMonoOn_of_deriv_pos (convex_Ici _) 
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t ht => by
        rw [(hd t).deriv]
        rw [interior_Ici] at ht
        exact mul_pos ht (Real.sinh_pos_iff.mpr ht))
    have h := hm (show (0:ℝ)∈Ici 0 by simp) (show v∈Ici (0:ℝ) by exact hv.le) hv
    change 0<Real.cosh v-Real.sinh v/v
    apply sub_pos.mpr
    apply (div_lt_iff₀ hv).2
    simp only [F,zero_mul,Real.sinh_zero,sub_zero] at h
    linarith only [h,show v*Real.cosh v=Real.cosh v*v by ring]

theorem correction (a : ℕ) (ha : a=1 ∨ a=2) {L : ℝ} (hL : 0<L) :
    qa a L * Rp a (L*4) = Vp a (L*4) := by
  rw [mul_comm L 4,qa,div_mul_cancel₀ _ (regular_pos a ha (mul_pos (by norm_num) hL)).ne']

theorem columns_projected_top (a : ℕ) (ha : a=1 ∨ a=2) {L : ℝ} (hL : 0<L) (s : ℝ) (j : Fin 2) :
    columns true L a 4 s 0 j=0 := by
  simp only [columns,if_true,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,outer,regular,decaying,
    Matrix.cons_val_zero,←mul_assoc,correction a ha hL,sub_self]

theorem block_projected_top (n : Lattice) (a : ℕ) (ha : a=1 ∨ a=2) {L : ℝ} (hL : 0<L) (s : ℝ) :
    cR KWXprimeU0.PiCoord * assemble n a (columns true L a 4 s)=0 := by
  have he : cR KWXprimeU0.PiCoord * Ec (-(a:ℤ)) = 0 := by
    rcases ha with rfl | rfl <;> norm_num [positive_matrix,add_mul,Ec_mul]
  have ht : cR KWXprimeU0.PiCoord * (Tn n * Ec a)=0 := by
    rw [(T_flip n a ha).1,←mul_assoc,he,zero_mul]
  simp only [assemble,blk,columns_projected_top a ha hL,Complex.ofReal_zero,zero_smul,zero_add,
    mul_add,Matrix.mul_smul,ht,he,smul_zero,add_zero]

theorem projected_top (k : ℕ) (n : Lattice) (s : ℝ) :
    cR KWXprimeU0.PiCoord * branch true k n 4 s=0 := by
  by_cases hn : n=0
  · subst n
    simp only [branch,if_pos rfl,if_true,kPlus_zero,mul_add,Matrix.mul_smul,positive_matrix,
      add_mul,Ec_mul]
    norm_num
  · simp only [branch,if_neg hn,mul_add,block_projected_top n 1 (Or.inl rfl) (radius_pos k hn),
      block_projected_top n 2 (Or.inr rfl) (radius_pos k hn),add_zero]

end Input3AllPeriod
