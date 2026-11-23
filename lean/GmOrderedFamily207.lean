import GmOrderedExpansion207
import GmOrderedProfiles207
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
namespace GmActualOrderedBlock207
noncomputable def slot : Fin 8 → Fin 4 := ![0,1,1,1,2,2,2,3]
noncomputable def coord : Fin 8 → Fin 3 := ![0,0,1,2,0,1,2,0]
noncomputable def degree : Fin 8 → ℕ := ![0,1,1,1,1,1,1,0]
noncomputable def weights (a : ℕ) : Fin 8 → M24 :=
  ![Ec (a : ℤ), (-Complex.I) • (Ec (a : ℤ) * Jc 0),
    (-Complex.I) • (Ec (a : ℤ) * Jc 1), (-Complex.I) • (Ec (a : ℤ) * Jc 2),
    (-Complex.I) • (Jc 0 * Ec (a : ℤ)), (-Complex.I) • (Jc 1 * Ec (a : ℤ)),
    (-Complex.I) • (Jc 2 * Ec (a : ℤ)), Ec (-(a : ℤ))]
noncomputable def velocity (j : Fin 3) (i : Fin 8) : ℝ := if coord i = j then 1 else 0
noncomputable def blockCurve (a : ℕ) (y s : ℝ) (β : Bool) (ξ : Fin 3 → ℝ)
    (j : Fin 3) (t : ℝ) : M24 :=
  let η := fun k => ξ k + if k = j then t else 0
  let ρ := Real.sqrt (∑ k, (η k)^2)
  let T := ((ρ⁻¹ : ℝ) : ℂ) • ((-Complex.I) • ∑ k, (η k : ℂ) • Jc k)
  (profile a y s β 0 ρ : ℂ) • Ec (a : ℤ) +
    (profile a y s β 1 ρ : ℂ) • (Ec (a : ℤ) * T) +
    (profile a y s β 2 ρ : ℂ) • (T * Ec (a : ℤ)) +
    (profile a y s β 3 ρ : ℂ) • Ec (-(a : ℤ))

noncomputable def term (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real)
    (j : Fin 3) (t : Real) (i : Fin 8) : M24 :=
  (((profile a y s b (slot i) (Real.sqrt ((xi j+t)^2+transverse xi j)) *
    ((xi (coord i) + velocity j i*t) / Real.sqrt ((xi j+t)^2+transverse xi j)) ^ degree i *
    ((0+0*t) / Real.sqrt ((xi j+t)^2+transverse xi j)) ^ (0:Nat) : Real) : Complex) • weights a i)

theorem term_0 (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real) (j : Fin 3) (t : Real) :
    term a y s b xi j t 0 = ((profile a y s b 0 (Real.sqrt ((xi j+t)^2+transverse xi j)) : Real) : Complex) • Ec (a : Int) := by
  change ((profile a y s b 0 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 0 + (if (0 : Fin 3) = j then 1 else 0)*t) / (Real.sqrt ((xi j+t)^2+transverse xi j)))^0 * ((0+0*t)/(Real.sqrt ((xi j+t)^2+transverse xi j)))^(0:Nat) : Real) : Complex) • (Ec (a : Int)) = _
  simp only [pow_zero, pow_one, mul_one]

theorem term_1 (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real) (j : Fin 3) (t : Real) :
    term a y s b xi j t 1 = ((profile a y s b 1 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 0 + if (0 : Fin 3) = j then t else 0) / (Real.sqrt ((xi j+t)^2+transverse xi j))) : Real) : Complex) • ((-Complex.I) • (Ec (a : Int) * Jc 0)) := by
  change ((profile a y s b 1 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 0 + (if (0 : Fin 3) = j then 1 else 0)*t) / (Real.sqrt ((xi j+t)^2+transverse xi j)))^1 * ((0+0*t)/(Real.sqrt ((xi j+t)^2+transverse xi j)))^(0:Nat) : Real) : Complex) • ((-Complex.I) • (Ec (a : Int) * Jc 0)) = _
  simp only [pow_zero, pow_one, mul_one]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem term_2 (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real) (j : Fin 3) (t : Real) :
    term a y s b xi j t 2 = ((profile a y s b 1 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 1 + if (1 : Fin 3) = j then t else 0) / (Real.sqrt ((xi j+t)^2+transverse xi j))) : Real) : Complex) • ((-Complex.I) • (Ec (a : Int) * Jc 1)) := by
  change ((profile a y s b 1 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 1 + (if (1 : Fin 3) = j then 1 else 0)*t) / (Real.sqrt ((xi j+t)^2+transverse xi j)))^1 * ((0+0*t)/(Real.sqrt ((xi j+t)^2+transverse xi j)))^(0:Nat) : Real) : Complex) • ((-Complex.I) • (Ec (a : Int) * Jc 1)) = _
  simp only [pow_zero, pow_one, mul_one]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem term_3 (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real) (j : Fin 3) (t : Real) :
    term a y s b xi j t 3 = ((profile a y s b 1 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 2 + if (2 : Fin 3) = j then t else 0) / (Real.sqrt ((xi j+t)^2+transverse xi j))) : Real) : Complex) • ((-Complex.I) • (Ec (a : Int) * Jc 2)) := by
  change ((profile a y s b 1 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 2 + (if (2 : Fin 3) = j then 1 else 0)*t) / (Real.sqrt ((xi j+t)^2+transverse xi j)))^1 * ((0+0*t)/(Real.sqrt ((xi j+t)^2+transverse xi j)))^(0:Nat) : Real) : Complex) • ((-Complex.I) • (Ec (a : Int) * Jc 2)) = _
  simp only [pow_zero, pow_one, mul_one]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem term_4 (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real) (j : Fin 3) (t : Real) :
    term a y s b xi j t 4 = ((profile a y s b 2 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 0 + if (0 : Fin 3) = j then t else 0) / (Real.sqrt ((xi j+t)^2+transverse xi j))) : Real) : Complex) • ((-Complex.I) • (Jc 0 * Ec (a : Int))) := by
  change ((profile a y s b 2 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 0 + (if (0 : Fin 3) = j then 1 else 0)*t) / (Real.sqrt ((xi j+t)^2+transverse xi j)))^1 * ((0+0*t)/(Real.sqrt ((xi j+t)^2+transverse xi j)))^(0:Nat) : Real) : Complex) • ((-Complex.I) • (Jc 0 * Ec (a : Int))) = _
  simp only [pow_zero, pow_one, mul_one]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem term_5 (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real) (j : Fin 3) (t : Real) :
    term a y s b xi j t 5 = ((profile a y s b 2 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 1 + if (1 : Fin 3) = j then t else 0) / (Real.sqrt ((xi j+t)^2+transverse xi j))) : Real) : Complex) • ((-Complex.I) • (Jc 1 * Ec (a : Int))) := by
  change ((profile a y s b 2 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 1 + (if (1 : Fin 3) = j then 1 else 0)*t) / (Real.sqrt ((xi j+t)^2+transverse xi j)))^1 * ((0+0*t)/(Real.sqrt ((xi j+t)^2+transverse xi j)))^(0:Nat) : Real) : Complex) • ((-Complex.I) • (Jc 1 * Ec (a : Int))) = _
  simp only [pow_zero, pow_one, mul_one]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem term_6 (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real) (j : Fin 3) (t : Real) :
    term a y s b xi j t 6 = ((profile a y s b 2 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 2 + if (2 : Fin 3) = j then t else 0) / (Real.sqrt ((xi j+t)^2+transverse xi j))) : Real) : Complex) • ((-Complex.I) • (Jc 2 * Ec (a : Int))) := by
  change ((profile a y s b 2 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 2 + (if (2 : Fin 3) = j then 1 else 0)*t) / (Real.sqrt ((xi j+t)^2+transverse xi j)))^1 * ((0+0*t)/(Real.sqrt ((xi j+t)^2+transverse xi j)))^(0:Nat) : Real) : Complex) • ((-Complex.I) • (Jc 2 * Ec (a : Int))) = _
  simp only [pow_zero, pow_one, mul_one]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem term_7 (a : Nat) (y s : Real) (b : Bool) (xi : Fin 3 → Real) (j : Fin 3) (t : Real) :
    term a y s b xi j t 7 = ((profile a y s b 3 (Real.sqrt ((xi j+t)^2+transverse xi j)) : Real) : Complex) • Ec (-(a : Int)) := by
  change ((profile a y s b 3 (Real.sqrt ((xi j+t)^2+transverse xi j)) * ((xi 0 + (if (0 : Fin 3) = j then 1 else 0)*t) / (Real.sqrt ((xi j+t)^2+transverse xi j)))^0 * ((0+0*t)/(Real.sqrt ((xi j+t)^2+transverse xi j)))^(0:Nat) : Real) : Complex) • (Ec (-(a : Int))) = _
  simp only [pow_zero, pow_one, mul_one]

theorem entire_curve (a : ℕ) (y s : ℝ) (β : Bool) (ξ : Fin 3 → ℝ) (j : Fin 3) :
    blockCurve a y s β ξ j = fun t => ∑ i : Fin 8,
      ((profile a y s β (slot i) (Real.sqrt ((ξ j+t)^2+transverse ξ j)) *
        ((ξ (coord i) + velocity j i*t) / Real.sqrt ((ξ j+t)^2+transverse ξ j)) ^ degree i *
        ((0+0*t) / Real.sqrt ((ξ j+t)^2+transverse ξ j)) ^ (0:ℕ) : ℝ) : ℂ) • weights a i := by
  funext t
  change blockCurve a y s β ξ j t = ∑ i : Fin 8, term a y s β ξ j t i
  rw [Fin.sum_univ_eight, term_0, term_1, term_2, term_3, term_4, term_5, term_6, term_7]
  unfold blockCurve
  dsimp only
  rw [curve_radicand, ordered_expansion]
  simp only [Fin.sum_univ_three]
  abel

theorem radial_guards (ξ : Fin 3 → ℝ) (j : Fin 3) (hr : 1 ≤ radius ξ) :
    0 ≤ transverse ξ j ∧ 0 < (ξ j)^2 + transverse ξ j ∧
      radius ξ = Real.sqrt ((ξ j)^2 + transverse ξ j) := by
  refine ⟨transverse_nonneg ξ j, ?_, ?_⟩
  · rw [split_radius]
    have h : 0 < Real.sqrt (∑ k : Fin 3, (ξ k)^2) := lt_of_lt_of_le zero_lt_one hr
    exact Real.sqrt_pos.mp h
  · rw [split_radius]; rfl

theorem angular_guards (ξ : Fin 3 → ℝ) (j : Fin 3) :
    (∀ i : Fin 8, degree i + 0 ≤ 2) ∧
    (∀ i : Fin 8, |ξ (coord i)| ≤ radius ξ) ∧
    (∀ i : Fin 8, |velocity j i| ≤ 1) := by
  refine ⟨?_, fun i => coordinate_bound ξ (coord i), ?_⟩
  · intro i; fin_cases i <;> norm_num [degree]
  · intro i; unfold velocity; split_ifs <;> norm_num
end GmActualOrderedBlock207
