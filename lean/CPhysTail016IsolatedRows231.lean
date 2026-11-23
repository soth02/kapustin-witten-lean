import CPhysTail016Clearing231
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016IsolatedRows231
theorem castLT6 (hh : (6 : Fin (24+24)).val < 24) :
    (Fin.castLT (6 : Fin (24+24)) hh : Fin 24) = 6 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]
theorem castLT21 (hh : (21 : Fin (24+24)).val < 24) :
    (Fin.castLT (21 : Fin (24+24)) hh : Fin 24) = 21 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]
theorem subNat30 (hh : 24 ≤ (30 : Fin (24+24)).val) :
    Fin.subNat 24 (30 : Fin (24+24)) hh = (6 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]
theorem subNat45 (hh : 24 ≤ (45 : Fin (24+24)).val) :
    Fin.subNat 24 (45 : Fin (24+24)) hh = (21 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem realification_row6 (h : ℝ) (j : Fin (24+24)) :
    realification h 6 j = if j = 6 then diagonal h
      else if j = 45 then (15/2 * (p h)⁻¹) else 0 := by
  fin_cases j <;> norm_num [realification, residual_row6, residual_row21,
    Fin.addCases, castLT6, castLT21, subNat30, subNat45,
    Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row21 (h : ℝ) (j : Fin (24+24)) :
    realification h 21 j = if j = 21 then diagonal h
      else if j = 30 then -(15/2 * (p h)⁻¹) else 0 := by
  fin_cases j <;> norm_num [realification, residual_row6, residual_row21,
    Fin.addCases, castLT6, castLT21, subNat30, subNat45,
    Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row30 (h : ℝ) (j : Fin (24+24)) :
    realification h 30 j = if j = 30 then diagonal h
      else if j = 21 then -(15/2 * (p h)⁻¹) else 0 := by
  fin_cases j <;> norm_num [realification, residual_row6, residual_row21,
    Fin.addCases, castLT6, castLT21, subNat30, subNat45,
    Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row45 (h : ℝ) (j : Fin (24+24)) :
    realification h 45 j = if j = 45 then diagonal h
      else if j = 6 then (15/2 * (p h)⁻¹) else 0 := by
  fin_cases j <;> norm_num [realification, residual_row6, residual_row21,
    Fin.addCases, castLT6, castLT21, subNat30, subNat45,
    Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem literal_rows_reduced
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24))
    (hi : i.val = 6 ∨ i.val = 21 ∨ i.val = 30 ∨ i.val = 45) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  rcases hi with hi | hi | hi | hi
  · have he : i = (6 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 6 j.val) z = _
    rw [q_row6, realification_row6]
    split_ifs <;> simp only [mul_zero, mul_neg,
      clear_diagonal z hz0 hz1, clear_coupling z hz0 hz1]
  · have he : i = (21 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 21 j.val) z = _
    rw [q_row21, realification_row21]
    split_ifs <;> simp only [mul_zero, mul_neg,
      clear_diagonal z hz0 hz1, clear_coupling z hz0 hz1]
  · have he : i = (30 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 30 j.val) z = _
    rw [q_row30, realification_row30]
    split_ifs <;> simp only [mul_zero, mul_neg,
      clear_diagonal z hz0 hz1, clear_coupling z hz0 hz1]
  · have he : i = (45 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 45 j.val) z = _
    rw [q_row45, realification_row45]
    split_ifs <;> simp only [mul_zero, mul_neg,
      clear_diagonal z hz0 hz1, clear_coupling z hz0 hz1]

theorem literal_tail016_isolated_rows
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 6 ∨ i.val = 21 ∨ i.val = 30 ∨ i.val = 45) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hR : R4 = residual h := by
    simp only [R4, F4, J4, residual, mode, zero_smul, add_zero]
  have hA : Ar = realification h := by
    exact congrArg ((fun (R : Matrix (Fin 24) (Fin 24) ℂ) =>
      fun (r c : Fin (24+24)) => Fin.addCases
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).re) (fun (b : Fin 24) => -(R a b).im) c)
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).im) (fun (b : Fin 24) => (R a b).re) c) r) :
      Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24+24)) (Fin (24+24)) ℝ) hR
  rw [hA]
  exact literal_rows_reduced z hz0 hz1 i j hi



end CPhysTail016IsolatedRows231
