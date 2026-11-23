import GmOffDiagSym159
import GmOffDiagOverlap159
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmEqualHeight251
theorem iterate_diff_sub251 {E : Type*} [AddCommGroup E] (j : Fin 3) :
    ∀ (k : ℕ) (f g : (Fin 3 → ℤ) → E),
      Nat.iterate (diff j) k (fun m : Fin 3 → ℤ => f m - g m) =
        fun m : Fin 3 → ℤ => Nat.iterate (diff j) k f m - Nat.iterate (diff j) k g m := by
  intro k
  induction k with
  | zero => intro f g; rfl
  | succ k ih =>
    intro f g
    have hd : diff j (fun m : Fin 3 → ℤ => f m - g m) =
        fun m : Fin 3 → ℤ => diff j f m - diff j g m := by
      funext m
      simp only [diff]
      abel
    show Nat.iterate (diff j) k (diff j (fun m : Fin 3 → ℤ => f m - g m)) =
      fun m : Fin 3 → ℤ => Nat.iterate (diff j) k (diff j f) m - Nat.iterate (diff j) k (diff j g) m
    rw [hd]
    exact ih (diff j f) (diff j g)
theorem mult_one_sixth251 (i : Fin 5) (j : Fin 3) (y : ℝ) :
    Nat.iterate (diff j) 6 (fun m : Fin 3 → ℤ => mult i 1 m y) = 0 := by
  have hxi : ∀ (a b : Fin 3 → ℤ) (k : Fin 3), xi (a + b) k = xi a k + xi b k := by
    intro a b k
    simp only [xi, Pi.add_apply, Int.cast_add, mul_add]
  have hx0 : ∀ k : Fin 3, xi 0 k = 0 := by
    intro k
    simp only [xi, Pi.zero_apply, Int.cast_zero, mul_zero]
  have hHn : ∀ (a b : Fin 3 → ℤ), Hn (a + b) = Hn a + Hn b := by
    intro a b
    show (-Complex.I) • ∑ k : Fin 3, ((xi (a + b) k : ℝ) : ℂ) • Jc k =
      (-Complex.I) • ∑ k : Fin 3, ((xi a k : ℝ) : ℂ) • Jc k +
        (-Complex.I) • ∑ k : Fin 3, ((xi b k : ℝ) : ℂ) • Jc k
    simp only [hxi, Complex.ofReal_add, add_smul, Finset.sum_add_distrib, smul_add]
  have hH0 : Hn 0 = 0 := by
    show (-Complex.I) • ∑ k : Fin 3, ((xi 0 k : ℝ) : ℂ) • Jc k = 0
    simp only [hx0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero]
  -- the first difference in direction j is the constant c
  have hc : ∀ m : Fin 3 → ℤ,
      mult i 1 (m + ej j) y - mult i 1 m y = mult i 1 (ej j) y - mult i 1 0 y := by
    intro m
    unfold mult
    split_ifs
    · simp only [sub_self]
    · simp only [hxi, hx0]
      rw [← sub_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    · simp only [hxi, hx0]
      rw [← sub_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    · simp only [hxi, hx0]
      rw [← sub_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    · simp only [hHn, hH0, mul_one, smul_add, smul_zero, add_zero]
      abel
  have h1 : diff j (fun m : Fin 3 → ℤ => mult i 1 m y) =
      fun _ : Fin 3 → ℤ => mult i 1 (ej j) y - mult i 1 0 y := funext fun m => hc m
  have h2 : diff j (fun _ : Fin 3 → ℤ => mult i 1 (ej j) y - mult i 1 0 y) = 0 := by
    funext m
    simp only [diff, sub_self, Pi.zero_apply]
  have h0 : diff j (0 : (Fin 3 → ℤ) → M24) = 0 := by
    funext m
    simp only [diff, Pi.zero_apply, sub_self]
  show Nat.iterate (diff j) 4 (diff j (diff j (fun m : Fin 3 → ℤ => mult i 1 m y))) = 0
  rw [h1, h2]
  exact Function.iterate_fixed h0 4
theorem equal_height_sixth251
    (hjump : ∀ (i : Fin 5) (n : Fin 3 → ℤ) (y : ℝ), 0 < y →
      mult i (kPlus n y y) n y - mult i (kMinus n y y) n y = mult i 1 n y)
    (i : Fin 5) (j : Fin 3) (y : ℝ) (hy : 0 < y) :
    Nat.iterate (diff j) 6 (fun m : Fin 3 → ℤ => mult i (kPlus m y y) m y) =
      Nat.iterate (diff j) 6 (fun m : Fin 3 → ℤ => mult i (kMinus m y y) m y) := by
  have h1 : (fun m : Fin 3 → ℤ => mult i (kPlus m y y) m y - mult i (kMinus m y y) m y) =
      fun m : Fin 3 → ℤ => mult i 1 m y := funext fun m => hjump i m y hy
  have h2 : Nat.iterate (diff j) 6
        (fun m : Fin 3 → ℤ => mult i (kPlus m y y) m y - mult i (kMinus m y y) m y) =
      fun m : Fin 3 → ℤ =>
        Nat.iterate (diff j) 6 (fun m : Fin 3 → ℤ => mult i (kPlus m y y) m y) m -
          Nat.iterate (diff j) 6 (fun m : Fin 3 → ℤ => mult i (kMinus m y y) m y) m :=
    iterate_diff_sub251 j 6 (fun m : Fin 3 → ℤ => mult i (kPlus m y y) m y)
      (fun m : Fin 3 → ℤ => mult i (kMinus m y y) m y)
  rw [h1, mult_one_sixth251] at h2
  funext m
  have h3 := congrFun h2 m
  simp only [Pi.zero_apply] at h3
  exact sub_eq_zero.mp h3.symm
end GmEqualHeight251
