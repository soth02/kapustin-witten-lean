import Dense14GuardProjection657
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense14Structural657
noncomputable def v14_0 : Fin 8 → ℚ := ![(-22527 / 200000), (4213 / 62500), (5047 / 500000), (44533 / 1000000), (-16459 / 1000000), (5393 / 1000000), (-863 / 125000), (1451 / 1000000)]

noncomputable def v14_9 : Fin 8 → ℚ := ![(-25911 / 1000000), (-48017 / 200000), (58747 / 125000), (-79573 / 200000), (138297 / 500000), (-97863 / 1000000), (932 / 15625), (-29149 / 500000)]

noncomputable def v14_14 : Fin 8 → ℚ := ![(-9411 / 1000000), (26939 / 200000), (-246317 / 1000000), (205049 / 1000000), (-130493 / 1000000), (5019 / 125000), (-45601 / 1000000), (5313 / 1000000)]

noncomputable def v14_16 : Fin 8 → ℚ := ![(9411 / 1000000), (-26939 / 200000), (246317 / 1000000), (-205049 / 1000000), (130493 / 1000000), (-5019 / 125000), (45601 / 1000000), (-5313 / 1000000)]

noncomputable def v14_27 : Fin 8 → ℚ := ![(22527 / 200000), (-4213 / 62500), (-5047 / 500000), (-44533 / 1000000), (16459 / 1000000), (-5393 / 1000000), (863 / 125000), (-1451 / 1000000)]

noncomputable def v14_37 : Fin 8 → ℚ := ![(-9411 / 1000000), (26939 / 200000), (-246317 / 1000000), (205049 / 1000000), (-130493 / 1000000), (5019 / 125000), (-45601 / 1000000), (5313 / 1000000)]

noncomputable def v14_41 : Fin 8 → ℚ := ![(-9411 / 1000000), (26939 / 200000), (-246317 / 1000000), (205049 / 1000000), (-130493 / 1000000), (5019 / 125000), (-45601 / 1000000), (5313 / 1000000)]

noncomputable def v14_42 : Fin 8 → ℚ := ![(-25911 / 1000000), (-48017 / 200000), (58747 / 125000), (-79573 / 200000), (138297 / 500000), (-97863 / 1000000), (932 / 15625), (-29149 / 500000)]

theorem selector14 (u : ℕ → ℝ) (j : Fin 48) :
 (if j.val ∈ idx 0 then u ((idx 0).idxOf j.val) else 0) = (if j = 0 then u 0 else 0) + (if j = 9 then u 1 else 0) + (if j = 14 then u 2 else 0) + (if j = 16 then u 3 else 0) + (if j = 27 then u 4 else 0) + (if j = 37 then u 5 else 0) + (if j = 41 then u 6 else 0) + (if j = 42 then u 7 else 0) := by
 fin_cases j <;> norm_num [idx, List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem rawcol14_0 (l : Fin 8) :
 (((raw 0).getD l.val []).getD 2 []).getD 0 0 = v14_0 l := by
 fin_cases l <;> rfl

theorem rawcol14_9 (l : Fin 8) :
 (((raw 0).getD l.val []).getD 2 []).getD 1 0 = v14_9 l := by
 fin_cases l <;> rfl

theorem rawcol14_14 (l : Fin 8) :
 (((raw 0).getD l.val []).getD 2 []).getD 2 0 = v14_14 l := by
 fin_cases l <;> rfl

theorem rawcol14_16 (l : Fin 8) :
 (((raw 0).getD l.val []).getD 2 []).getD 3 0 = v14_16 l := by
 fin_cases l <;> rfl

theorem rawcol14_27 (l : Fin 8) :
 (((raw 0).getD l.val []).getD 2 []).getD 4 0 = v14_27 l := by
 fin_cases l <;> rfl

theorem rawcol14_37 (l : Fin 8) :
 (((raw 0).getD l.val []).getD 2 []).getD 5 0 = v14_37 l := by
 fin_cases l <;> rfl

theorem rawcol14_41 (l : Fin 8) :
 (((raw 0).getD l.val []).getD 2 []).getD 6 0 = v14_41 l := by
 fin_cases l <;> rfl

theorem rawcol14_42 (l : Fin 8) :
 (((raw 0).getD l.val []).getD 2 []).getD 7 0 = v14_42 l := by
 fin_cases l <;> rfl

theorem Cj_row14_all (l : Fin 8) (j : Fin 48) : Cj l 14 j = (if j = 0 then (v14_0 l : ℝ) else 0) + (if j = 9 then (v14_9 l : ℝ) else 0) + (if j = 14 then (v14_14 l : ℝ) else 0) + (if j = 16 then (v14_16 l : ℝ) else 0) + (if j = 27 then (v14_27 l : ℝ) else 0) + (if j = 37 then (v14_37 l : ℝ) else 0) + (if j = 41 then (v14_41 l : ℝ) else 0) + (if j = 42 then (v14_42 l : ℝ) else 0) := by
 rw [guard_projection14_literal]
 simpa only [rawcol14_0, rawcol14_9, rawcol14_14, rawcol14_16, rawcol14_27, rawcol14_37, rawcol14_41, rawcol14_42] using
   (selector14 (fun n => (((((raw 0).getD l.val []).getD 2 []).getD n 0 : ℚ) : ℝ)) j)

end Dense14Structural657
