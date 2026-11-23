import Input3SparsePhysicalRows
open KWFmu370 KWStaticKWAlgebra KWOperatorConjugation KWA4NahmTau
set_option autoImplicit false
noncomputable section
namespace Input3RawSymbol

private theorem M0_r3 (v : St) : rowSum (KWXprimeU0.M 0 (ix 1 0)) v = (v.1 2 0) := by
  have hr : KWXprimeU0.M 0 (ix 1 0) = ((Pi.single (6:Fin 24) (1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M1_r3 (v : St) : rowSum (KWXprimeU0.M 1 (ix 1 0)) v = (-v.2 3 0) := by
  have hr : KWXprimeU0.M 1 (ix 1 0) = ((Pi.single (21:Fin 24) (-1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M2_r3 (v : St) : rowSum (KWXprimeU0.M 2 (ix 1 0)) v = (-v.1 0 0) := by
  have hr : KWXprimeU0.M 2 (ix 1 0) = ((Pi.single (0:Fin 24) (-1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M3_r3 (v : St) : rowSum (KWXprimeU0.M 3 (ix 1 0)) v = (v.2 1 0) := by
  have hr : KWXprimeU0.M 3 (ix 1 0) = ((Pi.single (15:Fin 24) (1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem B1_r3 (v : St) : rowSum (KWXprimeU0.B1 (ix 1 0)) v = (-v.1 3 2) + (-v.2 0 1) := by
  have hr : KWXprimeU0.B1 (ix 1 0) = ((Pi.single (11:Fin 24) (-1:ℚ)) + (Pi.single (13:Fin 24) (-1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> first
      | (change (-1:ℚ) = (-1:ℚ) + (0:ℚ); norm_num)
      | (change (-1:ℚ) = (0:ℚ) + (-1:ℚ); norm_num)
      | (change (0:ℚ) = (0:ℚ) + (0:ℚ); norm_num)
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

theorem symbol_r1_c0 (t : ℝ) (u : St) (d : Fin 4 → St) :
    symbol t u d 1 0 = jets t u d 1 0 := by
  rw [symbol_scalar,Fin.sum_univ_four,M0_r3,M1_r3,M2_r3,M3_r3,B1_r3]
  change _ = (((d 0).1 2 0+(0*u.1 2 2-0*u.1 2 1))-((d 2).1 0 0+(0*u.1 0 2-0*u.1 0 1))-(u.2 0 1*(t*1)-u.2 0 2*(t*0))-((t*0)*u.2 2 2-(t*0)*u.2 2 1))+(-(((d 1).2 3 0+(0*u.2 3 2-0*u.2 3 1))-((d 3).2 1 0+(0*u.2 1 2-0*u.2 1 1))+(u.1 1 1*(t*0)-u.1 1 2*(t*0))-(u.1 3 1*(t*0)-u.1 3 2*(t*1))))
  ring

private theorem M0_r4 (v : St) : rowSum (KWXprimeU0.M 0 (ix 1 1)) v = (v.1 2 1) := by
  have hr : KWXprimeU0.M 0 (ix 1 1) = ((Pi.single (7:Fin 24) (1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M1_r4 (v : St) : rowSum (KWXprimeU0.M 1 (ix 1 1)) v = (-v.2 3 1) := by
  have hr : KWXprimeU0.M 1 (ix 1 1) = ((Pi.single (22:Fin 24) (-1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M2_r4 (v : St) : rowSum (KWXprimeU0.M 2 (ix 1 1)) v = (-v.1 0 1) := by
  have hr : KWXprimeU0.M 2 (ix 1 1) = ((Pi.single (1:Fin 24) (-1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M3_r4 (v : St) : rowSum (KWXprimeU0.M 3 (ix 1 1)) v = (v.2 1 1) := by
  have hr : KWXprimeU0.M 3 (ix 1 1) = ((Pi.single (16:Fin 24) (1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem B1_r4 (v : St) : rowSum (KWXprimeU0.B1 (ix 1 1)) v = (v.2 0 0) + (v.2 2 2) := by
  have hr : KWXprimeU0.B1 (ix 1 1) = ((Pi.single (12:Fin 24) (1:ℚ)) + (Pi.single (20:Fin 24) (1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> first
      | (change (0:ℚ) = (0:ℚ) + (0:ℚ); norm_num)
      | (change (1:ℚ) = (0:ℚ) + (1:ℚ); norm_num)
      | (change (1:ℚ) = (1:ℚ) + (0:ℚ); norm_num)
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

theorem symbol_r1_c1 (t : ℝ) (u : St) (d : Fin 4 → St) :
    symbol t u d 1 1 = jets t u d 1 1 := by
  rw [symbol_scalar,Fin.sum_univ_four,M0_r4,M1_r4,M2_r4,M3_r4,B1_r4]
  change _ = (((d 0).1 2 1+(0*u.1 2 0-0*u.1 2 2))-((d 2).1 0 1+(0*u.1 0 0-0*u.1 0 2))-(u.2 0 2*(t*0)-u.2 0 0*(t*1))-((t*0)*u.2 2 0-(t*1)*u.2 2 2))+(-(((d 1).2 3 1+(0*u.2 3 0-0*u.2 3 2))-((d 3).2 1 1+(0*u.2 1 0-0*u.2 1 2))+(u.1 1 2*(t*0)-u.1 1 0*(t*0))-(u.1 3 2*(t*0)-u.1 3 0*(t*0))))
  ring

private theorem M0_r5 (v : St) : rowSum (KWXprimeU0.M 0 (ix 1 2)) v = (v.1 2 2) := by
  have hr : KWXprimeU0.M 0 (ix 1 2) = ((Pi.single (8:Fin 24) (1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M1_r5 (v : St) : rowSum (KWXprimeU0.M 1 (ix 1 2)) v = (-v.2 3 2) := by
  have hr : KWXprimeU0.M 1 (ix 1 2) = ((Pi.single (23:Fin 24) (-1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M2_r5 (v : St) : rowSum (KWXprimeU0.M 2 (ix 1 2)) v = (-v.1 0 2) := by
  have hr : KWXprimeU0.M 2 (ix 1 2) = ((Pi.single (2:Fin 24) (-1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem M3_r5 (v : St) : rowSum (KWXprimeU0.M 3 (ix 1 2)) v = (v.2 1 2) := by
  have hr : KWXprimeU0.M 3 (ix 1 2) = ((Pi.single (17:Fin 24) (1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> rfl
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

private theorem B1_r5 (v : St) : rowSum (KWXprimeU0.B1 (ix 1 2)) v = (v.1 3 0) + (-v.2 2 1) := by
  have hr : KWXprimeU0.B1 (ix 1 2) = ((Pi.single (9:Fin 24) (1:ℚ)) + (Pi.single (19:Fin 24) (-1:ℚ)) : Fin 24 → ℚ) := by
    funext j;fin_cases j <;> first
      | (change (-1:ℚ) = (0:ℚ) + (-1:ℚ); norm_num)
      | (change (0:ℚ) = (0:ℚ) + (0:ℚ); norm_num)
      | (change (1:ℚ) = (1:ℚ) + (0:ℚ); norm_num)
  rw [hr]
  simp only [eval_add,eval_single,Rat.cast_one,Rat.cast_neg,neg_mul,one_mul]
  rfl

theorem symbol_r1_c2 (t : ℝ) (u : St) (d : Fin 4 → St) :
    symbol t u d 1 2 = jets t u d 1 2 := by
  rw [symbol_scalar,Fin.sum_univ_four,M0_r5,M1_r5,M2_r5,M3_r5,B1_r5]
  change _ = (((d 0).1 2 2+(0*u.1 2 1-0*u.1 2 0))-((d 2).1 0 2+(0*u.1 0 1-0*u.1 0 0))-(u.2 0 0*(t*0)-u.2 0 1*(t*0))-((t*1)*u.2 2 1-(t*0)*u.2 2 0))+(-(((d 1).2 3 2+(0*u.2 3 1-0*u.2 3 0))-((d 3).2 1 2+(0*u.2 1 1-0*u.2 1 0))+(u.1 1 0*(t*0)-u.1 1 1*(t*0))-(u.1 3 0*(t*1)-u.1 3 1*(t*0))))
  ring

end Input3RawSymbol
