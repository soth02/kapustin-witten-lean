import Dense14GuardProjection657
set_option autoImplicit false
open scoped Matrix BigOperators
namespace Dense14Structural657

theorem idx_3_eq : idx 3 = [3, 13, 17, 18, 24, 33, 38, 40] := rfl

theorem mem_idx3_3 : (3 : Fin 48).val ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem idxOf_idx3_3 : (idx 3).idxOf (3 : Fin 48).val = 0 := by
  rw [idx_3_eq]; decide

theorem guard_projection3 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 3 j = if j.val ∈ idx 3 then
      (((((R 3).getD l.val []).getD 0 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · simp only [mem_idx3_3, idxOf_idx3_3, true_and]
  · intro g _ hg
    have hn : (3 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (3 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection3_literal (l : Fin 8) (j : Fin 48) :
    Cj l 3 j = if j.val ∈ idx 3 then
      (((((raw 3).getD l.val []).getD 0 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection3 raw l j

theorem mem_idx3_13 : (13 : Fin 48).val ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem idxOf_idx3_13 : (idx 3).idxOf (13 : Fin 48).val = 1 := by
  rw [idx_3_eq]; decide

theorem guard_projection13 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 13 j = if j.val ∈ idx 3 then
      (((((R 3).getD l.val []).getD 1 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · simp only [mem_idx3_13, idxOf_idx3_13, true_and]
  · intro g _ hg
    have hn : (13 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (13 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection13_literal (l : Fin 8) (j : Fin 48) :
    Cj l 13 j = if j.val ∈ idx 3 then
      (((((raw 3).getD l.val []).getD 1 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection13 raw l j

theorem mem_idx3_17 : (17 : Fin 48).val ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem idxOf_idx3_17 : (idx 3).idxOf (17 : Fin 48).val = 2 := by
  rw [idx_3_eq]; decide

theorem guard_projection17 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 17 j = if j.val ∈ idx 3 then
      (((((R 3).getD l.val []).getD 2 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · simp only [mem_idx3_17, idxOf_idx3_17, true_and]
  · intro g _ hg
    have hn : (17 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (17 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection17_literal (l : Fin 8) (j : Fin 48) :
    Cj l 17 j = if j.val ∈ idx 3 then
      (((((raw 3).getD l.val []).getD 2 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection17 raw l j

theorem mem_idx3_18 : (18 : Fin 48).val ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem idxOf_idx3_18 : (idx 3).idxOf (18 : Fin 48).val = 3 := by
  rw [idx_3_eq]; decide

theorem guard_projection18 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 18 j = if j.val ∈ idx 3 then
      (((((R 3).getD l.val []).getD 3 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · simp only [mem_idx3_18, idxOf_idx3_18, true_and]
  · intro g _ hg
    have hn : (18 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (18 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection18_literal (l : Fin 8) (j : Fin 48) :
    Cj l 18 j = if j.val ∈ idx 3 then
      (((((raw 3).getD l.val []).getD 3 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection18 raw l j

theorem mem_idx3_24 : (24 : Fin 48).val ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem idxOf_idx3_24 : (idx 3).idxOf (24 : Fin 48).val = 4 := by
  rw [idx_3_eq]; decide

theorem guard_projection24 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 24 j = if j.val ∈ idx 3 then
      (((((R 3).getD l.val []).getD 4 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · simp only [mem_idx3_24, idxOf_idx3_24, true_and]
  · intro g _ hg
    have hn : (24 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (24 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection24_literal (l : Fin 8) (j : Fin 48) :
    Cj l 24 j = if j.val ∈ idx 3 then
      (((((raw 3).getD l.val []).getD 4 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection24 raw l j

theorem mem_idx3_33 : (33 : Fin 48).val ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem idxOf_idx3_33 : (idx 3).idxOf (33 : Fin 48).val = 5 := by
  rw [idx_3_eq]; decide

theorem guard_projection33 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 33 j = if j.val ∈ idx 3 then
      (((((R 3).getD l.val []).getD 5 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · simp only [mem_idx3_33, idxOf_idx3_33, true_and]
  · intro g _ hg
    have hn : (33 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (33 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection33_literal (l : Fin 8) (j : Fin 48) :
    Cj l 33 j = if j.val ∈ idx 3 then
      (((((raw 3).getD l.val []).getD 5 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection33 raw l j

theorem mem_idx3_38 : (38 : Fin 48).val ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem idxOf_idx3_38 : (idx 3).idxOf (38 : Fin 48).val = 6 := by
  rw [idx_3_eq]; decide

theorem guard_projection38 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 38 j = if j.val ∈ idx 3 then
      (((((R 3).getD l.val []).getD 6 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · simp only [mem_idx3_38, idxOf_idx3_38, true_and]
  · intro g _ hg
    have hn : (38 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (38 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection38_literal (l : Fin 8) (j : Fin 48) :
    Cj l 38 j = if j.val ∈ idx 3 then
      (((((raw 3).getD l.val []).getD 6 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection38 raw l j

theorem mem_idx3_40 : (40 : Fin 48).val ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem idxOf_idx3_40 : (idx 3).idxOf (40 : Fin 48).val = 7 := by
  rw [idx_3_eq]; decide

theorem guard_projection40 (R : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (j : Fin 48) :
    correctionOf R l 40 j = if j.val ∈ idx 3 then
      (((((R 3).getD l.val []).getD 7 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := by
  unfold correctionOf
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · simp only [mem_idx3_40, idxOf_idx3_40, true_and]
  · intro g _ hg
    have hn : (40 : ℕ) ∉ idx g := by
      fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg ⊢
    change (if (40 : ℕ) ∈ idx g ∧ j.val ∈ idx g then _ else 0) = 0
    exact if_neg (fun h => hn h.1)
  · simp

theorem guard_projection40_literal (l : Fin 8) (j : Fin 48) :
    Cj l 40 j = if j.val ∈ idx 3 then
      (((((raw 3).getD l.val []).getD 7 []).getD ((idx 3).idxOf j.val) 0 : ℚ) : ℝ)
      else 0 := guard_projection40 raw l j

noncomputable def v38_3 : Fin 8 → ℚ := ![(-22527 / 200000), (4213 / 62500), (5047 / 500000), (44533 / 1000000), (-16459 / 1000000), (5393 / 1000000), (-863 / 125000), (1451 / 1000000)]

noncomputable def v38_13 : Fin 8 → ℚ := ![(9411 / 1000000), (-26939 / 200000), (246317 / 1000000), (-205049 / 1000000), (130493 / 1000000), (-5019 / 125000), (45601 / 1000000), (-5313 / 1000000)]

noncomputable def v38_17 : Fin 8 → ℚ := ![(9411 / 1000000), (-26939 / 200000), (246317 / 1000000), (-205049 / 1000000), (130493 / 1000000), (-5019 / 125000), (45601 / 1000000), (-5313 / 1000000)]

noncomputable def v38_18 : Fin 8 → ℚ := ![(25911 / 1000000), (48017 / 200000), (-58747 / 125000), (79573 / 200000), (-138297 / 500000), (97863 / 1000000), (-932 / 15625), (29149 / 500000)]

noncomputable def v38_24 : Fin 8 → ℚ := ![(-22527 / 200000), (4213 / 62500), (5047 / 500000), (44533 / 1000000), (-16459 / 1000000), (5393 / 1000000), (-863 / 125000), (1451 / 1000000)]

noncomputable def v38_33 : Fin 8 → ℚ := ![(-25911 / 1000000), (-48017 / 200000), (58747 / 125000), (-79573 / 200000), (138297 / 500000), (-97863 / 1000000), (932 / 15625), (-29149 / 500000)]

noncomputable def v38_38 : Fin 8 → ℚ := ![(-9411 / 1000000), (26939 / 200000), (-246317 / 1000000), (205049 / 1000000), (-130493 / 1000000), (5019 / 125000), (-45601 / 1000000), (5313 / 1000000)]

noncomputable def v38_40 : Fin 8 → ℚ := ![(9411 / 1000000), (-26939 / 200000), (246317 / 1000000), (-205049 / 1000000), (130493 / 1000000), (-5019 / 125000), (45601 / 1000000), (-5313 / 1000000)]

noncomputable def v3_3 : Fin 8 → ℚ := ![(-25061 / 1000000), (59509 / 1000000), (26619 / 1000000), (12507 / 1000000), (-1167 / 250000), (-3943 / 1000000), (-98 / 15625), (-1241 / 250000)]

noncomputable def v3_13 : Fin 8 → ℚ := ![(22527 / 200000), (-4213 / 62500), (-5047 / 500000), (-44533 / 1000000), (16459 / 1000000), (-5393 / 1000000), (863 / 125000), (-1451 / 1000000)]

noncomputable def v3_18 : Fin 8 → ℚ := ![(-27071 / 250000), (214281 / 1000000), (33713 / 1000000), (59857 / 1000000), (-72843 / 1000000), (-2577 / 100000), (-48439 / 1000000), (-30411 / 1000000)]

noncomputable def v3_33 : Fin 8 → ℚ := ![(27071 / 250000), (-214281 / 1000000), (-33713 / 1000000), (-59857 / 1000000), (72843 / 1000000), (2577 / 100000), (48439 / 1000000), (30411 / 1000000)]

noncomputable def v18_18 : Fin 8 → ℚ := ![(134731 / 500000), (486087 / 1000000), (-431311 / 500000), (792249 / 1000000), (-112287 / 200000), (1419 / 6250), (-11751 / 100000), (18111 / 250000)]

noncomputable def v18_33 : Fin 8 → ℚ := ![(-134731 / 500000), (-486087 / 1000000), (431311 / 500000), (-792249 / 1000000), (112287 / 200000), (-1419 / 6250), (11751 / 100000), (-18111 / 250000)]

theorem selector38 (u : ℕ → ℝ) (j : Fin 48) :
    (if j.val ∈ idx 3 then u ((idx 3).idxOf j.val) else 0) =
      (if j = 3 then u 0 else 0) + (if j = 13 then u 1 else 0) +
      (if j = 17 then u 2 else 0) + (if j = 18 then u 3 else 0) +
      (if j = 24 then u 4 else 0) + (if j = 33 then u 5 else 0) +
      (if j = 38 then u 6 else 0) + (if j = 40 then u 7 else 0) := by
  rw [idx_3_eq]
  fin_cases j <;> norm_num [List.idxOf_cons, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem rawcol3_3 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 0 []).getD 0 0 = v3_3 l := by
  fin_cases l <;> rfl

theorem Cj_3_3 (l : Fin 8) : Cj l 3 3 = (v3_3 l : ℝ) := by
  rw [guard_projection3_literal]
  simp only [mem_idx3_3, idxOf_idx3_3, if_true, rawcol3_3]

theorem rawcol3_13 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 0 []).getD 1 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_3_13 (l : Fin 8) : Cj l 3 13 = (v3_13 l : ℝ) := by
  rw [guard_projection3_literal]
  simp only [mem_idx3_13, idxOf_idx3_13, if_true, rawcol3_13]

theorem rawcol3_17 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 0 []).getD 2 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_3_17 (l : Fin 8) : Cj l 3 17 = (v3_13 l : ℝ) := by
  rw [guard_projection3_literal]
  simp only [mem_idx3_17, idxOf_idx3_17, if_true, rawcol3_17]

theorem rawcol3_18 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 0 []).getD 3 0 = v3_18 l := by
  fin_cases l <;> rfl

theorem Cj_3_18 (l : Fin 8) : Cj l 3 18 = (v3_18 l : ℝ) := by
  rw [guard_projection3_literal]
  simp only [mem_idx3_18, idxOf_idx3_18, if_true, rawcol3_18]

theorem rawcol3_24 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 0 []).getD 4 0 = v3_3 l := by
  fin_cases l <;> rfl

theorem Cj_3_24 (l : Fin 8) : Cj l 3 24 = (v3_3 l : ℝ) := by
  rw [guard_projection3_literal]
  simp only [mem_idx3_24, idxOf_idx3_24, if_true, rawcol3_24]

theorem rawcol3_33 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 0 []).getD 5 0 = v3_33 l := by
  fin_cases l <;> rfl

theorem Cj_3_33 (l : Fin 8) : Cj l 3 33 = (v3_33 l : ℝ) := by
  rw [guard_projection3_literal]
  simp only [mem_idx3_33, idxOf_idx3_33, if_true, rawcol3_33]

theorem rawcol3_38 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 0 []).getD 6 0 = v38_3 l := by
  fin_cases l <;> rfl

theorem Cj_3_38 (l : Fin 8) : Cj l 3 38 = (v38_3 l : ℝ) := by
  rw [guard_projection3_literal]
  simp only [mem_idx3_38, idxOf_idx3_38, if_true, rawcol3_38]

theorem rawcol3_40 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 0 []).getD 7 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_3_40 (l : Fin 8) : Cj l 3 40 = (v3_13 l : ℝ) := by
  rw [guard_projection3_literal]
  simp only [mem_idx3_40, idxOf_idx3_40, if_true, rawcol3_40]

theorem rawcol13_3 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 1 []).getD 0 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_13_3 (l : Fin 8) : Cj l 13 3 = (v3_13 l : ℝ) := by
  rw [guard_projection13_literal]
  simp only [mem_idx3_3, idxOf_idx3_3, if_true, rawcol13_3]

theorem rawcol13_13 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 1 []).getD 1 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_13_13 (l : Fin 8) : Cj l 13 13 = (v38_38 l : ℝ) := by
  rw [guard_projection13_literal]
  simp only [mem_idx3_13, idxOf_idx3_13, if_true, rawcol13_13]

theorem rawcol13_17 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 1 []).getD 2 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_13_17 (l : Fin 8) : Cj l 13 17 = (v38_38 l : ℝ) := by
  rw [guard_projection13_literal]
  simp only [mem_idx3_17, idxOf_idx3_17, if_true, rawcol13_17]

theorem rawcol13_18 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 1 []).getD 3 0 = v38_33 l := by
  fin_cases l <;> rfl

theorem Cj_13_18 (l : Fin 8) : Cj l 13 18 = (v38_33 l : ℝ) := by
  rw [guard_projection13_literal]
  simp only [mem_idx3_18, idxOf_idx3_18, if_true, rawcol13_18]

theorem rawcol13_24 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 1 []).getD 4 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_13_24 (l : Fin 8) : Cj l 13 24 = (v3_13 l : ℝ) := by
  rw [guard_projection13_literal]
  simp only [mem_idx3_24, idxOf_idx3_24, if_true, rawcol13_24]

theorem rawcol13_33 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 1 []).getD 5 0 = v38_18 l := by
  fin_cases l <;> rfl

theorem Cj_13_33 (l : Fin 8) : Cj l 13 33 = (v38_18 l : ℝ) := by
  rw [guard_projection13_literal]
  simp only [mem_idx3_33, idxOf_idx3_33, if_true, rawcol13_33]

theorem rawcol13_38 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 1 []).getD 6 0 = v38_13 l := by
  fin_cases l <;> rfl

theorem Cj_13_38 (l : Fin 8) : Cj l 13 38 = (v38_13 l : ℝ) := by
  rw [guard_projection13_literal]
  simp only [mem_idx3_38, idxOf_idx3_38, if_true, rawcol13_38]

theorem rawcol13_40 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 1 []).getD 7 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_13_40 (l : Fin 8) : Cj l 13 40 = (v38_38 l : ℝ) := by
  rw [guard_projection13_literal]
  simp only [mem_idx3_40, idxOf_idx3_40, if_true, rawcol13_40]

theorem rawcol17_3 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 2 []).getD 0 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_17_3 (l : Fin 8) : Cj l 17 3 = (v3_13 l : ℝ) := by
  rw [guard_projection17_literal]
  simp only [mem_idx3_3, idxOf_idx3_3, if_true, rawcol17_3]

theorem rawcol17_13 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 2 []).getD 1 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_17_13 (l : Fin 8) : Cj l 17 13 = (v38_38 l : ℝ) := by
  rw [guard_projection17_literal]
  simp only [mem_idx3_13, idxOf_idx3_13, if_true, rawcol17_13]

theorem rawcol17_17 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 2 []).getD 2 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_17_17 (l : Fin 8) : Cj l 17 17 = (v38_38 l : ℝ) := by
  rw [guard_projection17_literal]
  simp only [mem_idx3_17, idxOf_idx3_17, if_true, rawcol17_17]

theorem rawcol17_18 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 2 []).getD 3 0 = v38_33 l := by
  fin_cases l <;> rfl

theorem Cj_17_18 (l : Fin 8) : Cj l 17 18 = (v38_33 l : ℝ) := by
  rw [guard_projection17_literal]
  simp only [mem_idx3_18, idxOf_idx3_18, if_true, rawcol17_18]

theorem rawcol17_24 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 2 []).getD 4 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_17_24 (l : Fin 8) : Cj l 17 24 = (v3_13 l : ℝ) := by
  rw [guard_projection17_literal]
  simp only [mem_idx3_24, idxOf_idx3_24, if_true, rawcol17_24]

theorem rawcol17_33 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 2 []).getD 5 0 = v38_18 l := by
  fin_cases l <;> rfl

theorem Cj_17_33 (l : Fin 8) : Cj l 17 33 = (v38_18 l : ℝ) := by
  rw [guard_projection17_literal]
  simp only [mem_idx3_33, idxOf_idx3_33, if_true, rawcol17_33]

theorem rawcol17_38 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 2 []).getD 6 0 = v38_13 l := by
  fin_cases l <;> rfl

theorem Cj_17_38 (l : Fin 8) : Cj l 17 38 = (v38_13 l : ℝ) := by
  rw [guard_projection17_literal]
  simp only [mem_idx3_38, idxOf_idx3_38, if_true, rawcol17_38]

theorem rawcol17_40 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 2 []).getD 7 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_17_40 (l : Fin 8) : Cj l 17 40 = (v38_38 l : ℝ) := by
  rw [guard_projection17_literal]
  simp only [mem_idx3_40, idxOf_idx3_40, if_true, rawcol17_40]

theorem rawcol18_3 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 3 []).getD 0 0 = v3_18 l := by
  fin_cases l <;> rfl

theorem Cj_18_3 (l : Fin 8) : Cj l 18 3 = (v3_18 l : ℝ) := by
  rw [guard_projection18_literal]
  simp only [mem_idx3_3, idxOf_idx3_3, if_true, rawcol18_3]

theorem rawcol18_13 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 3 []).getD 1 0 = v38_33 l := by
  fin_cases l <;> rfl

theorem Cj_18_13 (l : Fin 8) : Cj l 18 13 = (v38_33 l : ℝ) := by
  rw [guard_projection18_literal]
  simp only [mem_idx3_13, idxOf_idx3_13, if_true, rawcol18_13]

theorem rawcol18_17 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 3 []).getD 2 0 = v38_33 l := by
  fin_cases l <;> rfl

theorem Cj_18_17 (l : Fin 8) : Cj l 18 17 = (v38_33 l : ℝ) := by
  rw [guard_projection18_literal]
  simp only [mem_idx3_17, idxOf_idx3_17, if_true, rawcol18_17]

theorem rawcol18_18 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 3 []).getD 3 0 = v18_18 l := by
  fin_cases l <;> rfl

theorem Cj_18_18 (l : Fin 8) : Cj l 18 18 = (v18_18 l : ℝ) := by
  rw [guard_projection18_literal]
  simp only [mem_idx3_18, idxOf_idx3_18, if_true, rawcol18_18]

theorem rawcol18_24 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 3 []).getD 4 0 = v3_18 l := by
  fin_cases l <;> rfl

theorem Cj_18_24 (l : Fin 8) : Cj l 18 24 = (v3_18 l : ℝ) := by
  rw [guard_projection18_literal]
  simp only [mem_idx3_24, idxOf_idx3_24, if_true, rawcol18_24]

theorem rawcol18_33 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 3 []).getD 5 0 = v18_33 l := by
  fin_cases l <;> rfl

theorem Cj_18_33 (l : Fin 8) : Cj l 18 33 = (v18_33 l : ℝ) := by
  rw [guard_projection18_literal]
  simp only [mem_idx3_33, idxOf_idx3_33, if_true, rawcol18_33]

theorem rawcol18_38 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 3 []).getD 6 0 = v38_18 l := by
  fin_cases l <;> rfl

theorem Cj_18_38 (l : Fin 8) : Cj l 18 38 = (v38_18 l : ℝ) := by
  rw [guard_projection18_literal]
  simp only [mem_idx3_38, idxOf_idx3_38, if_true, rawcol18_38]

theorem rawcol18_40 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 3 []).getD 7 0 = v38_33 l := by
  fin_cases l <;> rfl

theorem Cj_18_40 (l : Fin 8) : Cj l 18 40 = (v38_33 l : ℝ) := by
  rw [guard_projection18_literal]
  simp only [mem_idx3_40, idxOf_idx3_40, if_true, rawcol18_40]

theorem rawcol24_3 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 4 []).getD 0 0 = v3_3 l := by
  fin_cases l <;> rfl

theorem Cj_24_3 (l : Fin 8) : Cj l 24 3 = (v3_3 l : ℝ) := by
  rw [guard_projection24_literal]
  simp only [mem_idx3_3, idxOf_idx3_3, if_true, rawcol24_3]

theorem rawcol24_13 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 4 []).getD 1 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_24_13 (l : Fin 8) : Cj l 24 13 = (v3_13 l : ℝ) := by
  rw [guard_projection24_literal]
  simp only [mem_idx3_13, idxOf_idx3_13, if_true, rawcol24_13]

theorem rawcol24_17 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 4 []).getD 2 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_24_17 (l : Fin 8) : Cj l 24 17 = (v3_13 l : ℝ) := by
  rw [guard_projection24_literal]
  simp only [mem_idx3_17, idxOf_idx3_17, if_true, rawcol24_17]

theorem rawcol24_18 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 4 []).getD 3 0 = v3_18 l := by
  fin_cases l <;> rfl

theorem Cj_24_18 (l : Fin 8) : Cj l 24 18 = (v3_18 l : ℝ) := by
  rw [guard_projection24_literal]
  simp only [mem_idx3_18, idxOf_idx3_18, if_true, rawcol24_18]

theorem rawcol24_24 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 4 []).getD 4 0 = v3_3 l := by
  fin_cases l <;> rfl

theorem Cj_24_24 (l : Fin 8) : Cj l 24 24 = (v3_3 l : ℝ) := by
  rw [guard_projection24_literal]
  simp only [mem_idx3_24, idxOf_idx3_24, if_true, rawcol24_24]

theorem rawcol24_33 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 4 []).getD 5 0 = v3_33 l := by
  fin_cases l <;> rfl

theorem Cj_24_33 (l : Fin 8) : Cj l 24 33 = (v3_33 l : ℝ) := by
  rw [guard_projection24_literal]
  simp only [mem_idx3_33, idxOf_idx3_33, if_true, rawcol24_33]

theorem rawcol24_38 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 4 []).getD 6 0 = v38_3 l := by
  fin_cases l <;> rfl

theorem Cj_24_38 (l : Fin 8) : Cj l 24 38 = (v38_3 l : ℝ) := by
  rw [guard_projection24_literal]
  simp only [mem_idx3_38, idxOf_idx3_38, if_true, rawcol24_38]

theorem rawcol24_40 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 4 []).getD 7 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_24_40 (l : Fin 8) : Cj l 24 40 = (v3_13 l : ℝ) := by
  rw [guard_projection24_literal]
  simp only [mem_idx3_40, idxOf_idx3_40, if_true, rawcol24_40]

theorem rawcol33_3 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 5 []).getD 0 0 = v3_33 l := by
  fin_cases l <;> rfl

theorem Cj_33_3 (l : Fin 8) : Cj l 33 3 = (v3_33 l : ℝ) := by
  rw [guard_projection33_literal]
  simp only [mem_idx3_3, idxOf_idx3_3, if_true, rawcol33_3]

theorem rawcol33_13 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 5 []).getD 1 0 = v38_18 l := by
  fin_cases l <;> rfl

theorem Cj_33_13 (l : Fin 8) : Cj l 33 13 = (v38_18 l : ℝ) := by
  rw [guard_projection33_literal]
  simp only [mem_idx3_13, idxOf_idx3_13, if_true, rawcol33_13]

theorem rawcol33_17 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 5 []).getD 2 0 = v38_18 l := by
  fin_cases l <;> rfl

theorem Cj_33_17 (l : Fin 8) : Cj l 33 17 = (v38_18 l : ℝ) := by
  rw [guard_projection33_literal]
  simp only [mem_idx3_17, idxOf_idx3_17, if_true, rawcol33_17]

theorem rawcol33_18 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 5 []).getD 3 0 = v18_33 l := by
  fin_cases l <;> rfl

theorem Cj_33_18 (l : Fin 8) : Cj l 33 18 = (v18_33 l : ℝ) := by
  rw [guard_projection33_literal]
  simp only [mem_idx3_18, idxOf_idx3_18, if_true, rawcol33_18]

theorem rawcol33_24 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 5 []).getD 4 0 = v3_33 l := by
  fin_cases l <;> rfl

theorem Cj_33_24 (l : Fin 8) : Cj l 33 24 = (v3_33 l : ℝ) := by
  rw [guard_projection33_literal]
  simp only [mem_idx3_24, idxOf_idx3_24, if_true, rawcol33_24]

theorem rawcol33_33 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 5 []).getD 5 0 = v18_18 l := by
  fin_cases l <;> rfl

theorem Cj_33_33 (l : Fin 8) : Cj l 33 33 = (v18_18 l : ℝ) := by
  rw [guard_projection33_literal]
  simp only [mem_idx3_33, idxOf_idx3_33, if_true, rawcol33_33]

theorem rawcol33_38 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 5 []).getD 6 0 = v38_33 l := by
  fin_cases l <;> rfl

theorem Cj_33_38 (l : Fin 8) : Cj l 33 38 = (v38_33 l : ℝ) := by
  rw [guard_projection33_literal]
  simp only [mem_idx3_38, idxOf_idx3_38, if_true, rawcol33_38]

theorem rawcol33_40 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 5 []).getD 7 0 = v38_18 l := by
  fin_cases l <;> rfl

theorem Cj_33_40 (l : Fin 8) : Cj l 33 40 = (v38_18 l : ℝ) := by
  rw [guard_projection33_literal]
  simp only [mem_idx3_40, idxOf_idx3_40, if_true, rawcol33_40]

theorem rawcol38_3 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 6 []).getD 0 0 = v38_3 l := by
  fin_cases l <;> rfl

theorem Cj_38_3 (l : Fin 8) : Cj l 38 3 = (v38_3 l : ℝ) := by
  rw [guard_projection38_literal]
  simp only [mem_idx3_3, idxOf_idx3_3, if_true, rawcol38_3]

theorem rawcol38_13 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 6 []).getD 1 0 = v38_13 l := by
  fin_cases l <;> rfl

theorem Cj_38_13 (l : Fin 8) : Cj l 38 13 = (v38_13 l : ℝ) := by
  rw [guard_projection38_literal]
  simp only [mem_idx3_13, idxOf_idx3_13, if_true, rawcol38_13]

theorem rawcol38_17 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 6 []).getD 2 0 = v38_17 l := by
  fin_cases l <;> rfl

theorem Cj_38_17 (l : Fin 8) : Cj l 38 17 = (v38_17 l : ℝ) := by
  rw [guard_projection38_literal]
  simp only [mem_idx3_17, idxOf_idx3_17, if_true, rawcol38_17]

theorem rawcol38_18 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 6 []).getD 3 0 = v38_18 l := by
  fin_cases l <;> rfl

theorem Cj_38_18 (l : Fin 8) : Cj l 38 18 = (v38_18 l : ℝ) := by
  rw [guard_projection38_literal]
  simp only [mem_idx3_18, idxOf_idx3_18, if_true, rawcol38_18]

theorem rawcol38_24 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 6 []).getD 4 0 = v38_24 l := by
  fin_cases l <;> rfl

theorem Cj_38_24 (l : Fin 8) : Cj l 38 24 = (v38_24 l : ℝ) := by
  rw [guard_projection38_literal]
  simp only [mem_idx3_24, idxOf_idx3_24, if_true, rawcol38_24]

theorem rawcol38_33 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 6 []).getD 5 0 = v38_33 l := by
  fin_cases l <;> rfl

theorem Cj_38_33 (l : Fin 8) : Cj l 38 33 = (v38_33 l : ℝ) := by
  rw [guard_projection38_literal]
  simp only [mem_idx3_33, idxOf_idx3_33, if_true, rawcol38_33]

theorem rawcol38_38 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 6 []).getD 6 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_38_38 (l : Fin 8) : Cj l 38 38 = (v38_38 l : ℝ) := by
  rw [guard_projection38_literal]
  simp only [mem_idx3_38, idxOf_idx3_38, if_true, rawcol38_38]

theorem rawcol38_40 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 6 []).getD 7 0 = v38_40 l := by
  fin_cases l <;> rfl

theorem Cj_38_40 (l : Fin 8) : Cj l 38 40 = (v38_40 l : ℝ) := by
  rw [guard_projection38_literal]
  simp only [mem_idx3_40, idxOf_idx3_40, if_true, rawcol38_40]

theorem rawcol40_3 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 7 []).getD 0 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_40_3 (l : Fin 8) : Cj l 40 3 = (v3_13 l : ℝ) := by
  rw [guard_projection40_literal]
  simp only [mem_idx3_3, idxOf_idx3_3, if_true, rawcol40_3]

theorem rawcol40_13 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 7 []).getD 1 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_40_13 (l : Fin 8) : Cj l 40 13 = (v38_38 l : ℝ) := by
  rw [guard_projection40_literal]
  simp only [mem_idx3_13, idxOf_idx3_13, if_true, rawcol40_13]

theorem rawcol40_17 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 7 []).getD 2 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_40_17 (l : Fin 8) : Cj l 40 17 = (v38_38 l : ℝ) := by
  rw [guard_projection40_literal]
  simp only [mem_idx3_17, idxOf_idx3_17, if_true, rawcol40_17]

theorem rawcol40_18 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 7 []).getD 3 0 = v38_33 l := by
  fin_cases l <;> rfl

theorem Cj_40_18 (l : Fin 8) : Cj l 40 18 = (v38_33 l : ℝ) := by
  rw [guard_projection40_literal]
  simp only [mem_idx3_18, idxOf_idx3_18, if_true, rawcol40_18]

theorem rawcol40_24 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 7 []).getD 4 0 = v3_13 l := by
  fin_cases l <;> rfl

theorem Cj_40_24 (l : Fin 8) : Cj l 40 24 = (v3_13 l : ℝ) := by
  rw [guard_projection40_literal]
  simp only [mem_idx3_24, idxOf_idx3_24, if_true, rawcol40_24]

theorem rawcol40_33 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 7 []).getD 5 0 = v38_18 l := by
  fin_cases l <;> rfl

theorem Cj_40_33 (l : Fin 8) : Cj l 40 33 = (v38_18 l : ℝ) := by
  rw [guard_projection40_literal]
  simp only [mem_idx3_33, idxOf_idx3_33, if_true, rawcol40_33]

theorem rawcol40_38 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 7 []).getD 6 0 = v38_13 l := by
  fin_cases l <;> rfl

theorem Cj_40_38 (l : Fin 8) : Cj l 40 38 = (v38_13 l : ℝ) := by
  rw [guard_projection40_literal]
  simp only [mem_idx3_38, idxOf_idx3_38, if_true, rawcol40_38]

theorem rawcol40_40 (l : Fin 8) :
    (((raw 3).getD l.val []).getD 7 []).getD 7 0 = v38_38 l := by
  fin_cases l <;> rfl

theorem Cj_40_40 (l : Fin 8) : Cj l 40 40 = (v38_38 l : ℝ) := by
  rw [guard_projection40_literal]
  simp only [mem_idx3_40, idxOf_idx3_40, if_true, rawcol40_40]

theorem Cj_row38_all (l : Fin 8) (j : Fin 48) :
    Cj l 38 j =
      (if j = 3 then (v38_3 l : ℝ) else 0) + (if j = 13 then (v38_13 l : ℝ) else 0) +
      (if j = 17 then (v38_17 l : ℝ) else 0) + (if j = 18 then (v38_18 l : ℝ) else 0) +
      (if j = 24 then (v38_24 l : ℝ) else 0) + (if j = 33 then (v38_33 l : ℝ) else 0) +
      (if j = 38 then (v38_38 l : ℝ) else 0) + (if j = 40 then (v38_40 l : ℝ) else 0) := by
  rw [guard_projection38_literal]
  simpa only [rawcol38_3, rawcol38_13, rawcol38_17, rawcol38_18, rawcol38_24, rawcol38_33, rawcol38_38, rawcol38_40] using
    (selector38 (fun n => (((((raw 3).getD l.val []).getD 6 []).getD n 0 : ℚ) : ℝ)) j)

theorem selector_member38_3 : (3 : ℕ) ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem selector_member38_38 : (38 : ℕ) ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem selector_member38_40 : (40 : ℕ) ∈ idx 3 := by
  rw [idx_3_eq]; decide

theorem selector_nonmember38_14 : ¬ ∃ g : Fin 8, (38 : ℕ) ∈ idx g ∧ (14 : ℕ) ∈ idx g := by
  intro ⟨g, h⟩
  fin_cases g <;> norm_num [idx] at h

theorem selector_nonmember38_47 : ¬ ∃ g : Fin 8, (38 : ℕ) ∈ idx g ∧ (47 : ℕ) ∈ idx g := by
  intro ⟨g, h⟩
  fin_cases g <;> norm_num [idx] at h

theorem correctionOf_zero38 (l : Fin 8) (j : Fin 48) :
    correctionOf (fun _ => []) l 38 j = 0 := by
  simp [correctionOf]

theorem correctionOf_literal38_nonzero : correctionOf raw 0 38 38 ≠ 0 := by
  change Cj 0 38 38 ≠ 0
  rw [Cj_38_38]
  norm_num [v38_38]

theorem correctionOf_literal38_exterior (l : Fin 8) : correctionOf raw l 38 47 = 0 := by
  rw [guard_projection38, idx_3_eq]
  norm_num [Fin.coe_ofNat_eq_mod]

theorem same_group_row38_cases (i j : Fin (24 + 24)) (hi : i.val = 38)
    (h : ∃ g : Fin 8, i.val ∈ idx g ∧ j.val ∈ idx g) :
    i = 38 ∧ (j = 3 ∨ j = 13 ∨ j = 17 ∨ j = 18 ∨ j = 24 ∨ j = 33 ∨ j = 38 ∨ j = 40) := by
  refine ⟨Fin.ext hi, ?_⟩
  rcases h with ⟨g, hg1, hg2⟩
  rw [hi] at hg1
  have hg3 : g = 3 := by
    fin_cases g <;> norm_num [idx, Fin.ext_iff, Fin.coe_ofNat_eq_mod] at hg1 ⊢
  subst hg3
  rw [idx_3_eq] at hg2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg2
  rcases hg2 with hj | hj | hj | hj | hj | hj | hj | hj
  · exact Or.inl (Fin.ext hj)
  · exact Or.inr (Or.inl (Fin.ext hj))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext hj)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hj))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hj)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hj))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hj)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext hj)))))))

end Dense14Structural657
