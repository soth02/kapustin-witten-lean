import GmOffDiagOverlap159
import Mathlib.Topology.Instances.Matrix
open scoped BigOperators
open GmOffDiagOverlap159
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmConjDiff266

theorem conj_diff_general266
    (b : (Fin 3 → ℤ) → Matrix (Fin 24) (Fin 24) ℂ) (k : Fin 3) (j : ℕ)
    (n : Fin 3 → ℤ) :
    (Nat.iterate (diff k) j b (-n)).map (starRingEnd ℂ) =
      (-1 : ℂ)^j • Nat.iterate (diff k) j
        (fun m : Fin 3 → ℤ => (b (-m)).map (starRingEnd ℂ))
        (n - (j : ℤ) • ej k) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ((Nat.iterate (diff k) j b (-n + ej k) -
      Nat.iterate (diff k) j b (-n)).map (starRingEnd ℂ)) = _
    have ha : -n + ej k = -(n - ej k) := by abel
    rw [Matrix.map_sub _ (fun a b => map_sub (starRingEnd ℂ) a b), ha, ih, ih]
    have hb : n - ej k - (j : ℤ) • ej k = n - ((j + 1 : ℕ) : ℤ) • ej k := by
      push_cast
      rw [add_smul, one_smul]
      abel
    have hc : n - (j : ℤ) • ej k =
        (n - ((j + 1 : ℕ) : ℤ) • ej k) + ej k := by
      push_cast
      rw [add_smul, one_smul]
      abel
    rw [hb, hc]
    ext a c
    simp only [diff, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
    ring

theorem conj_diff_iter266 (b : (Fin 3 → ℤ) → Matrix (Fin 24) (Fin 24) ℂ) (k : Fin 3)
    (n : Fin 3 → ℤ) :
    (Nat.iterate (diff k) 6 b (-n)).map (starRingEnd ℂ) =
      Nat.iterate (diff k) 6 (fun m : Fin 3 → ℤ => (b (-m)).map (starRingEnd ℂ))
        (n - (6 : ℤ) • ej k) := by
  have h := conj_diff_general266 b k 6 n
  norm_num only [one_smul, Nat.cast_ofNat] at h
  exact h

theorem conj_dj_pow266 (k : Fin 3) (r : Fin 3 → ℝ) :
    (starRingEnd ℂ) (dj k r ^ 6) =
      Complex.exp (((2 * Real.pi * r k : ℝ) : ℂ) * Complex.I) * dj k r ^ 6 := by
  let z : ℂ := ((Real.pi / 3 * r k : ℝ) : ℂ) * Complex.I
  have hz : (starRingEnd ℂ) (-z) = z := by
    dsimp only [z]
    rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have he : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc : (starRingEnd ℂ) (dj k r) = -Complex.exp z * dj k r := by
    have hd : dj k r = Complex.exp (-z) - 1 := by
      dsimp [dj, z]
      rw [neg_mul]
    rw [hd]
    change (starRingEnd ℂ) (Complex.exp (-z) - 1) =
      -Complex.exp z * (Complex.exp (-z) - 1)
    rw [map_sub, map_one, ← Complex.exp_conj, hz]
    linear_combination he
  have hp : (-Complex.exp z)^6 = Complex.exp ((6 : ℂ) * z) := by
    have h := Complex.exp_nat_mul z 6
    norm_num only [Nat.cast_ofNat] at h
    rw [h]
    ring
  have harg : (6 : ℂ) * z = (((2 * Real.pi * r k : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    push_cast
    ring
  rw [map_pow, hc, mul_pow, hp, harg]
end GmConjDiff266
