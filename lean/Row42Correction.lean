import Dense285Q42
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557DenseRow18Imag336
open CPhysUnit557DenseRows18Polynomial285
noncomputable def cf (l : Fin 8) (u v : ℕ) : ℚ :=
  (((raw 0).getD l.val []).getD u []).getD v 0

theorem cj_row_0 (l : Fin 8) (j : Fin 48) :
  Cj l 0 j = if j.val ∈ ([0,9,14,16,27,37,41,42] : List ℕ) then
    (cf l 0 (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) : ℝ) else 0 := by
  unfold Cj
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, cf, Fin.coe_ofNat_eq_mod]
  · intro g _ hne
    fin_cases g <;> simp [idx, Fin.coe_ofNat_eq_mod] at hne ⊢
  · simp

theorem cj_row_9 (l : Fin 8) (j : Fin 48) :
  Cj l 9 j = if j.val ∈ ([0,9,14,16,27,37,41,42] : List ℕ) then
    (cf l 1 (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) : ℝ) else 0 := by
  unfold Cj
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, cf, Fin.coe_ofNat_eq_mod]
  · intro g _ hne
    fin_cases g <;> simp [idx, Fin.coe_ofNat_eq_mod] at hne ⊢
  · simp

theorem cj_row_14 (l : Fin 8) (j : Fin 48) :
  Cj l 14 j = if j.val ∈ ([0,9,14,16,27,37,41,42] : List ℕ) then
    (cf l 2 (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) : ℝ) else 0 := by
  unfold Cj
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, cf, Fin.coe_ofNat_eq_mod]
  · intro g _ hne
    fin_cases g <;> simp [idx, Fin.coe_ofNat_eq_mod] at hne ⊢
  · simp

theorem cj_row_16 (l : Fin 8) (j : Fin 48) :
  Cj l 16 j = if j.val ∈ ([0,9,14,16,27,37,41,42] : List ℕ) then
    (cf l 3 (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) : ℝ) else 0 := by
  unfold Cj
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, cf, Fin.coe_ofNat_eq_mod]
  · intro g _ hne
    fin_cases g <;> simp [idx, Fin.coe_ofNat_eq_mod] at hne ⊢
  · simp

theorem cj_row_27 (l : Fin 8) (j : Fin 48) :
  Cj l 27 j = if j.val ∈ ([0,9,14,16,27,37,41,42] : List ℕ) then
    (cf l 4 (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) : ℝ) else 0 := by
  unfold Cj
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, cf, Fin.coe_ofNat_eq_mod]
  · intro g _ hne
    fin_cases g <;> simp [idx, Fin.coe_ofNat_eq_mod] at hne ⊢
  · simp

theorem cj_row_37 (l : Fin 8) (j : Fin 48) :
  Cj l 37 j = if j.val ∈ ([0,9,14,16,27,37,41,42] : List ℕ) then
    (cf l 5 (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) : ℝ) else 0 := by
  unfold Cj
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, cf, Fin.coe_ofNat_eq_mod]
  · intro g _ hne
    fin_cases g <;> simp [idx, Fin.coe_ofNat_eq_mod] at hne ⊢
  · simp

theorem cj_row_41 (l : Fin 8) (j : Fin 48) :
  Cj l 41 j = if j.val ∈ ([0,9,14,16,27,37,41,42] : List ℕ) then
    (cf l 6 (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) : ℝ) else 0 := by
  unfold Cj
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, cf, Fin.coe_ofNat_eq_mod]
  · intro g _ hne
    fin_cases g <;> simp [idx, Fin.coe_ofNat_eq_mod] at hne ⊢
  · simp

theorem cj_row_42 (l : Fin 8) (j : Fin 48) :
  Cj l 42 j = if j.val ∈ ([0,9,14,16,27,37,41,42] : List ℕ) then
    (cf l 7 (([0,9,14,16,27,37,41,42] : List ℕ).idxOf j.val) : ℝ) else 0 := by
  unfold Cj
  rw [Finset.sum_eq_single (0 : Fin 8)]
  · norm_num [idx, cf, Fin.coe_ofNat_eq_mod]
  · intro g _ hne
    fin_cases g <;> simp [idx, Fin.coe_ofNat_eq_mod] at hne ⊢
  · simp

theorem cf_42_0 : ∀ l : Fin 8, cf l 7 0 = (![(27071/250000), (-214281/1000000), (-33713/1000000), (-59857/1000000), (72843/1000000), (2577/100000), (48439/1000000), (30411/1000000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_42_0 (l : Fin 8) : Cj l 42 0 = ((![(27071/250000), (-214281/1000000), (-33713/1000000), (-59857/1000000), (72843/1000000), (2577/100000), (48439/1000000), (30411/1000000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_42]
  change (cf l 7 0 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_42_0 l)

theorem a_42_0 (z : ℝ) : A48 z 42 0 = ((27071/250000) : ℝ) * (e z)^0 * (d z)^7 + ((-214281/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((-33713/1000000) : ℝ) * (e z)^2 * (d z)^5 + ((-59857/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((72843/1000000) : ℝ) * (e z)^4 * (d z)^3 + ((2577/100000) : ℝ) * (e z)^5 * (d z)^2 + ((48439/1000000) : ℝ) * (e z)^6 * (d z)^1 + ((30411/1000000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_0]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem b_42_0 (z : ℝ) : B48 z 42 0 = ((-214281/500000) : ℝ) * (e z)^0 * (d z)^7 + ((-33713/250000) : ℝ) * (e z)^1 * (d z)^6 + ((-179571/500000) : ℝ) * (e z)^2 * (d z)^5 + ((72843/125000) : ℝ) * (e z)^3 * (d z)^4 + ((2577/10000) : ℝ) * (e z)^4 * (d z)^3 + ((145317/250000) : ℝ) * (e z)^5 * (d z)^2 + ((212877/500000) : ℝ) * (e z)^6 * (d z)^1 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_0]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_42_9 : ∀ l : Fin 8, cf l 7 1 = (![(134731/500000), (486087/1000000), (-431311/500000), (792249/1000000), (-112287/200000), (1419/6250), (-11751/100000), (18111/250000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_42_9 (l : Fin 8) : Cj l 42 9 = ((![(134731/500000), (486087/1000000), (-431311/500000), (792249/1000000), (-112287/200000), (1419/6250), (-11751/100000), (18111/250000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_42]
  change (cf l 7 1 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_42_9 l)

theorem a_42_9 (z : ℝ) : A48 z 42 9 = ((134731/500000) : ℝ) * (e z)^0 * (d z)^7 + ((486087/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((-431311/500000) : ℝ) * (e z)^2 * (d z)^5 + ((792249/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((-112287/200000) : ℝ) * (e z)^4 * (d z)^3 + ((1419/6250) : ℝ) * (e z)^5 * (d z)^2 + ((-11751/100000) : ℝ) * (e z)^6 * (d z)^1 + ((18111/250000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_9]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem b_42_9 (z : ℝ) : B48 z 42 9 = ((486087/500000) : ℝ) * (e z)^0 * (d z)^7 + ((-431311/125000) : ℝ) * (e z)^1 * (d z)^6 + ((2376747/500000) : ℝ) * (e z)^2 * (d z)^5 + ((-112287/25000) : ℝ) * (e z)^3 * (d z)^4 + ((1419/625) : ℝ) * (e z)^4 * (d z)^3 + ((-35253/25000) : ℝ) * (e z)^5 * (d z)^2 + ((126777/125000) : ℝ) * (e z)^6 * (d z)^1 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_9]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_42_14 : ∀ l : Fin 8, cf l 7 2 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_42_14 (l : Fin 8) : Cj l 42 14 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_42]
  change (cf l 7 2 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_42_14 l)

theorem a_42_14 (z : ℝ) : A48 z 42 14 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_14]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem b_42_14 (z : ℝ) : B48 z 42 14 = ((-48017/100000) : ℝ) * (e z)^0 * (d z)^7 + ((58747/31250) : ℝ) * (e z)^1 * (d z)^6 + ((-238719/100000) : ℝ) * (e z)^2 * (d z)^5 + ((138297/62500) : ℝ) * (e z)^3 * (d z)^4 + ((-97863/100000) : ℝ) * (e z)^4 * (d z)^3 + ((11184/15625) : ℝ) * (e z)^5 * (d z)^2 + ((-204043/250000) : ℝ) * (e z)^6 * (d z)^1 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_14]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_42_16 : ∀ l : Fin 8, cf l 7 3 = (![(25911/1000000), (48017/200000), (-58747/125000), (79573/200000), (-138297/500000), (97863/1000000), (-932/15625), (29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_42_16 (l : Fin 8) : Cj l 42 16 = ((![(25911/1000000), (48017/200000), (-58747/125000), (79573/200000), (-138297/500000), (97863/1000000), (-932/15625), (29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_42]
  change (cf l 7 3 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_42_16 l)

theorem a_42_16 (z : ℝ) : A48 z 42 16 = ((25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((-58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((-138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((-932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_16]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem b_42_16 (z : ℝ) : B48 z 42 16 = ((48017/100000) : ℝ) * (e z)^0 * (d z)^7 + ((-58747/31250) : ℝ) * (e z)^1 * (d z)^6 + ((238719/100000) : ℝ) * (e z)^2 * (d z)^5 + ((-138297/62500) : ℝ) * (e z)^3 * (d z)^4 + ((97863/100000) : ℝ) * (e z)^4 * (d z)^3 + ((-11184/15625) : ℝ) * (e z)^5 * (d z)^2 + ((204043/250000) : ℝ) * (e z)^6 * (d z)^1 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_16]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_42_27 : ∀ l : Fin 8, cf l 7 4 = (![(-27071/250000), (214281/1000000), (33713/1000000), (59857/1000000), (-72843/1000000), (-2577/100000), (-48439/1000000), (-30411/1000000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_42_27 (l : Fin 8) : Cj l 42 27 = ((![(-27071/250000), (214281/1000000), (33713/1000000), (59857/1000000), (-72843/1000000), (-2577/100000), (-48439/1000000), (-30411/1000000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_42]
  change (cf l 7 4 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_42_27 l)

theorem a_42_27 (z : ℝ) : A48 z 42 27 = ((-27071/250000) : ℝ) * (e z)^0 * (d z)^7 + ((214281/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((33713/1000000) : ℝ) * (e z)^2 * (d z)^5 + ((59857/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((-72843/1000000) : ℝ) * (e z)^4 * (d z)^3 + ((-2577/100000) : ℝ) * (e z)^5 * (d z)^2 + ((-48439/1000000) : ℝ) * (e z)^6 * (d z)^1 + ((-30411/1000000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_27]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem b_42_27 (z : ℝ) : B48 z 42 27 = ((214281/500000) : ℝ) * (e z)^0 * (d z)^7 + ((33713/250000) : ℝ) * (e z)^1 * (d z)^6 + ((179571/500000) : ℝ) * (e z)^2 * (d z)^5 + ((-72843/125000) : ℝ) * (e z)^3 * (d z)^4 + ((-2577/10000) : ℝ) * (e z)^4 * (d z)^3 + ((-145317/250000) : ℝ) * (e z)^5 * (d z)^2 + ((-212877/500000) : ℝ) * (e z)^6 * (d z)^1 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_27]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_42_37 : ∀ l : Fin 8, cf l 7 5 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_42_37 (l : Fin 8) : Cj l 42 37 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_42]
  change (cf l 7 5 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_42_37 l)

theorem a_42_37 (z : ℝ) : A48 z 42 37 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_37]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem b_42_37 (z : ℝ) : B48 z 42 37 = ((-48017/100000) : ℝ) * (e z)^0 * (d z)^7 + ((58747/31250) : ℝ) * (e z)^1 * (d z)^6 + ((-238719/100000) : ℝ) * (e z)^2 * (d z)^5 + ((138297/62500) : ℝ) * (e z)^3 * (d z)^4 + ((-97863/100000) : ℝ) * (e z)^4 * (d z)^3 + ((11184/15625) : ℝ) * (e z)^5 * (d z)^2 + ((-204043/250000) : ℝ) * (e z)^6 * (d z)^1 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_37]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_42_41 : ∀ l : Fin 8, cf l 7 6 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_42_41 (l : Fin 8) : Cj l 42 41 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_42]
  change (cf l 7 6 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_42_41 l)

theorem a_42_41 (z : ℝ) : A48 z 42 41 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_41]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem b_42_41 (z : ℝ) : B48 z 42 41 = ((-48017/100000) : ℝ) * (e z)^0 * (d z)^7 + ((58747/31250) : ℝ) * (e z)^1 * (d z)^6 + ((-238719/100000) : ℝ) * (e z)^2 * (d z)^5 + ((138297/62500) : ℝ) * (e z)^3 * (d z)^4 + ((-97863/100000) : ℝ) * (e z)^4 * (d z)^3 + ((11184/15625) : ℝ) * (e z)^5 * (d z)^2 + ((-204043/250000) : ℝ) * (e z)^6 * (d z)^1 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_41]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_42_42 : ∀ l : Fin 8, cf l 7 7 = (![(134731/500000), (486087/1000000), (-431311/500000), (792249/1000000), (-112287/200000), (1419/6250), (-11751/100000), (18111/250000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_42_42 (l : Fin 8) : Cj l 42 42 = ((![(134731/500000), (486087/1000000), (-431311/500000), (792249/1000000), (-112287/200000), (1419/6250), (-11751/100000), (18111/250000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_42]
  change (cf l 7 7 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_42_42 l)

theorem a_42_42 (z : ℝ) : A48 z 42 42 = ((134731/500000) : ℝ) * (e z)^0 * (d z)^7 + ((486087/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((-431311/500000) : ℝ) * (e z)^2 * (d z)^5 + ((792249/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((-112287/200000) : ℝ) * (e z)^4 * (d z)^3 + ((1419/6250) : ℝ) * (e z)^5 * (d z)^2 + ((-11751/100000) : ℝ) * (e z)^6 * (d z)^1 + ((18111/250000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem b_42_42 (z : ℝ) : B48 z 42 42 = ((486087/500000) : ℝ) * (e z)^0 * (d z)^7 + ((-431311/125000) : ℝ) * (e z)^1 * (d z)^6 + ((2376747/500000) : ℝ) * (e z)^2 * (d z)^5 + ((-112287/25000) : ℝ) * (e z)^3 * (d z)^4 + ((1419/625) : ℝ) * (e z)^4 * (d z)^3 + ((-35253/25000) : ℝ) * (e z)^5 * (d z)^2 + ((126777/125000) : ℝ) * (e z)^6 * (d z)^1 := by
  simp only [B48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_42_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_0_42 : ∀ l : Fin 8, cf l 0 7 = (![(27071/250000), (-214281/1000000), (-33713/1000000), (-59857/1000000), (72843/1000000), (2577/100000), (48439/1000000), (30411/1000000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_0_42 (l : Fin 8) : Cj l 0 42 = ((![(27071/250000), (-214281/1000000), (-33713/1000000), (-59857/1000000), (72843/1000000), (2577/100000), (48439/1000000), (30411/1000000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_0]
  change (cf l 0 7 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_0_42 l)

theorem a_0_42 (z : ℝ) : A48 z 0 42 = ((27071/250000) : ℝ) * (e z)^0 * (d z)^7 + ((-214281/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((-33713/1000000) : ℝ) * (e z)^2 * (d z)^5 + ((-59857/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((72843/1000000) : ℝ) * (e z)^4 * (d z)^3 + ((2577/100000) : ℝ) * (e z)^5 * (d z)^2 + ((48439/1000000) : ℝ) * (e z)^6 * (d z)^1 + ((30411/1000000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_0_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_9_42 : ∀ l : Fin 8, cf l 1 7 = (![(134731/500000), (486087/1000000), (-431311/500000), (792249/1000000), (-112287/200000), (1419/6250), (-11751/100000), (18111/250000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_9_42 (l : Fin 8) : Cj l 9 42 = ((![(134731/500000), (486087/1000000), (-431311/500000), (792249/1000000), (-112287/200000), (1419/6250), (-11751/100000), (18111/250000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_9]
  change (cf l 1 7 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_9_42 l)

theorem a_9_42 (z : ℝ) : A48 z 9 42 = ((134731/500000) : ℝ) * (e z)^0 * (d z)^7 + ((486087/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((-431311/500000) : ℝ) * (e z)^2 * (d z)^5 + ((792249/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((-112287/200000) : ℝ) * (e z)^4 * (d z)^3 + ((1419/6250) : ℝ) * (e z)^5 * (d z)^2 + ((-11751/100000) : ℝ) * (e z)^6 * (d z)^1 + ((18111/250000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_9_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_14_42 : ∀ l : Fin 8, cf l 2 7 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_14_42 (l : Fin 8) : Cj l 14 42 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_14]
  change (cf l 2 7 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_14_42 l)

theorem a_14_42 (z : ℝ) : A48 z 14 42 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_14_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_16_42 : ∀ l : Fin 8, cf l 3 7 = (![(25911/1000000), (48017/200000), (-58747/125000), (79573/200000), (-138297/500000), (97863/1000000), (-932/15625), (29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_16_42 (l : Fin 8) : Cj l 16 42 = ((![(25911/1000000), (48017/200000), (-58747/125000), (79573/200000), (-138297/500000), (97863/1000000), (-932/15625), (29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_16]
  change (cf l 3 7 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_16_42 l)

theorem a_16_42 (z : ℝ) : A48 z 16 42 = ((25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((-58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((-138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((-932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_16_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_27_42 : ∀ l : Fin 8, cf l 4 7 = (![(-27071/250000), (214281/1000000), (33713/1000000), (59857/1000000), (-72843/1000000), (-2577/100000), (-48439/1000000), (-30411/1000000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_27_42 (l : Fin 8) : Cj l 27 42 = ((![(-27071/250000), (214281/1000000), (33713/1000000), (59857/1000000), (-72843/1000000), (-2577/100000), (-48439/1000000), (-30411/1000000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_27]
  change (cf l 4 7 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_27_42 l)

theorem a_27_42 (z : ℝ) : A48 z 27 42 = ((-27071/250000) : ℝ) * (e z)^0 * (d z)^7 + ((214281/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((33713/1000000) : ℝ) * (e z)^2 * (d z)^5 + ((59857/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((-72843/1000000) : ℝ) * (e z)^4 * (d z)^3 + ((-2577/100000) : ℝ) * (e z)^5 * (d z)^2 + ((-48439/1000000) : ℝ) * (e z)^6 * (d z)^1 + ((-30411/1000000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_27_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_37_42 : ∀ l : Fin 8, cf l 5 7 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_37_42 (l : Fin 8) : Cj l 37 42 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_37]
  change (cf l 5 7 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_37_42 l)

theorem a_37_42 (z : ℝ) : A48 z 37 42 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_37_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_41_42 : ∀ l : Fin 8, cf l 6 7 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_41_42 (l : Fin 8) : Cj l 41 42 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_41]
  change (cf l 6 7 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_41_42 l)

theorem a_41_42 (z : ℝ) : A48 z 41 42 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_41_42]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_9_0 : ∀ l : Fin 8, cf l 1 0 = (![(27071/250000), (-214281/1000000), (-33713/1000000), (-59857/1000000), (72843/1000000), (2577/100000), (48439/1000000), (30411/1000000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_9_0 (l : Fin 8) : Cj l 9 0 = ((![(27071/250000), (-214281/1000000), (-33713/1000000), (-59857/1000000), (72843/1000000), (2577/100000), (48439/1000000), (30411/1000000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_9]
  change (cf l 1 0 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_9_0 l)

theorem a_9_0 (z : ℝ) : A48 z 9 0 = ((27071/250000) : ℝ) * (e z)^0 * (d z)^7 + ((-214281/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((-33713/1000000) : ℝ) * (e z)^2 * (d z)^5 + ((-59857/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((72843/1000000) : ℝ) * (e z)^4 * (d z)^3 + ((2577/100000) : ℝ) * (e z)^5 * (d z)^2 + ((48439/1000000) : ℝ) * (e z)^6 * (d z)^1 + ((30411/1000000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_9_0]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_9_9 : ∀ l : Fin 8, cf l 1 1 = (![(134731/500000), (486087/1000000), (-431311/500000), (792249/1000000), (-112287/200000), (1419/6250), (-11751/100000), (18111/250000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_9_9 (l : Fin 8) : Cj l 9 9 = ((![(134731/500000), (486087/1000000), (-431311/500000), (792249/1000000), (-112287/200000), (1419/6250), (-11751/100000), (18111/250000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_9]
  change (cf l 1 1 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_9_9 l)

theorem a_9_9 (z : ℝ) : A48 z 9 9 = ((134731/500000) : ℝ) * (e z)^0 * (d z)^7 + ((486087/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((-431311/500000) : ℝ) * (e z)^2 * (d z)^5 + ((792249/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((-112287/200000) : ℝ) * (e z)^4 * (d z)^3 + ((1419/6250) : ℝ) * (e z)^5 * (d z)^2 + ((-11751/100000) : ℝ) * (e z)^6 * (d z)^1 + ((18111/250000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_9_9]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_9_14 : ∀ l : Fin 8, cf l 1 2 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_9_14 (l : Fin 8) : Cj l 9 14 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_9]
  change (cf l 1 2 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_9_14 l)

theorem a_9_14 (z : ℝ) : A48 z 9 14 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_9_14]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_9_16 : ∀ l : Fin 8, cf l 1 3 = (![(25911/1000000), (48017/200000), (-58747/125000), (79573/200000), (-138297/500000), (97863/1000000), (-932/15625), (29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_9_16 (l : Fin 8) : Cj l 9 16 = ((![(25911/1000000), (48017/200000), (-58747/125000), (79573/200000), (-138297/500000), (97863/1000000), (-932/15625), (29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_9]
  change (cf l 1 3 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_9_16 l)

theorem a_9_16 (z : ℝ) : A48 z 9 16 = ((25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((-58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((-138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((-932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_9_16]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_9_27 : ∀ l : Fin 8, cf l 1 4 = (![(-27071/250000), (214281/1000000), (33713/1000000), (59857/1000000), (-72843/1000000), (-2577/100000), (-48439/1000000), (-30411/1000000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_9_27 (l : Fin 8) : Cj l 9 27 = ((![(-27071/250000), (214281/1000000), (33713/1000000), (59857/1000000), (-72843/1000000), (-2577/100000), (-48439/1000000), (-30411/1000000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_9]
  change (cf l 1 4 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_9_27 l)

theorem a_9_27 (z : ℝ) : A48 z 9 27 = ((-27071/250000) : ℝ) * (e z)^0 * (d z)^7 + ((214281/1000000) : ℝ) * (e z)^1 * (d z)^6 + ((33713/1000000) : ℝ) * (e z)^2 * (d z)^5 + ((59857/1000000) : ℝ) * (e z)^3 * (d z)^4 + ((-72843/1000000) : ℝ) * (e z)^4 * (d z)^3 + ((-2577/100000) : ℝ) * (e z)^5 * (d z)^2 + ((-48439/1000000) : ℝ) * (e z)^6 * (d z)^1 + ((-30411/1000000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_9_27]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_9_37 : ∀ l : Fin 8, cf l 1 5 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_9_37 (l : Fin 8) : Cj l 9 37 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_9]
  change (cf l 1 5 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_9_37 l)

theorem a_9_37 (z : ℝ) : A48 z 9 37 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_9_37]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

theorem cf_9_41 : ∀ l : Fin 8, cf l 1 6 = (![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l := by
  decide +kernel

theorem cj_9_41 (l : Fin 8) : Cj l 9 41 = ((![(-25911/1000000), (-48017/200000), (58747/125000), (-79573/200000), (138297/500000), (-97863/1000000), (932/15625), (-29149/500000)] : Fin 8 → ℚ) l : ℝ) := by
  rw [cj_row_9]
  change (cf l 1 6 : ℝ) = _
  exact congrArg (fun q : ℚ => (q : ℝ)) (cf_9_41 l)

theorem a_9_41 (z : ℝ) : A48 z 9 41 = ((-25911/1000000) : ℝ) * (e z)^0 * (d z)^7 + ((-48017/200000) : ℝ) * (e z)^1 * (d z)^6 + ((58747/125000) : ℝ) * (e z)^2 * (d z)^5 + ((-79573/200000) : ℝ) * (e z)^3 * (d z)^4 + ((138297/500000) : ℝ) * (e z)^4 * (d z)^3 + ((-97863/1000000) : ℝ) * (e z)^5 * (d z)^2 + ((932/15625) : ℝ) * (e z)^6 * (d z)^1 + ((-29149/500000) : ℝ) * (e z)^7 * (d z)^0 := by
  simp only [A48, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cj_9_41]
  norm_num [Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod]
  <;> ring

end CPhysUnit557DenseRow18Imag336
