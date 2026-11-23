import GmLatticeHelpers213
import GmOffDiagOverlap159
import Mathlib.Data.Real.Pi.Bounds
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
/-! Literal lattice guard proofs from GmLatticeGuard244, checked locally with their four reviewed elementary helpers. -/
namespace Input3HRGuard

/-- Coordinate formula for the integer stencil point `n + k • e_j` (helper). -/
theorem shift_apply244 (n : Fin 3 → ℤ) (j : Fin 3) (k : ℕ) (l : Fin 3) :
    (n + k • ej j) l = n l + (if l = j then (k : ℤ) else 0) := by
  by_cases h : l = j <;> simp [ej, Pi.single_apply, h]

/-- Expansion of the squared length of the coordinate curve `x + t e_j` (helper). -/
theorem sum_shift_sq244 (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) :
    ∑ k : Fin 3, (x k + (if k = j then t else 0))^2 =
      (∑ k : Fin 3, (x k)^2) + 2 * t * x j + t^2 := by
  have h : ∀ k : Fin 3, (x k + (if k = j then t else 0))^2 =
      x k ^ 2 + (if k = j then 2 * t * x j + t^2 else 0) := by
    intro k
    by_cases hk : k = j
    · subst hk; rw [if_pos rfl, if_pos rfl]; ring
    · simp only [if_neg hk]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- `|xi n l| ≤ lam n` (helper). -/
theorem abs_xi_le_lam244 (n : Fin 3 → ℤ) (l : Fin 3) : |xi n l| ≤ lam n := by
  have hsum : (xi n l)^2 ≤ ∑ k : Fin 3, (xi n k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ l)
  exact Real.abs_le_sqrt hsum

/-- `|xi n l| = (π/3) |n_l|` (helper). -/
theorem abs_xi244 (n : Fin 3 → ℤ) (l : Fin 3) :
    |xi n l| = Real.pi / 3 * |(n l : ℝ)| := by
  show |Real.pi / 3 * (n l : ℝ)| = _
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.pi / 3)]

theorem sample_ne_zero244 (n : Fin 3 → ℤ) (hn : ∃ l : Fin 3, 12 < |(n l : ℝ)|)
    (j : Fin 3) (k : ℕ) (hk : k ≤ 6) : n + k • ej j ≠ 0 := by
  obtain ⟨l, hl⟩ := hn
  have hint : (12 : ℤ) < |n l| := by exact_mod_cast hl
  have hk' : (k : ℤ) ≤ 6 := by exact_mod_cast hk
  intro h
  have h' := congrFun h l
  rw [shift_apply244, Pi.zero_apply] at h'
  rcases lt_abs.mp hint with h1 | h1
  · split_ifs at h' <;> omega
  · split_ifs at h' <;> omega

theorem xi_shift244 (n : Fin 3 → ℤ) (j : Fin 3) (k : ℕ) :
    (fun l : Fin 3 => xi n l + (if l = j then (k : ℝ) * (Real.pi / 3) else 0)) =
      xi (n + k • ej j) := by
  funext l
  show xi n l + (if l = j then (k : ℝ) * (Real.pi / 3) else 0) = Real.pi / 3 * (((n + k • ej j) l : ℤ) : ℝ)
  rw [shift_apply244]
  show Real.pi / 3 * (n l : ℝ) + (if l = j then (k : ℝ) * (Real.pi / 3) else 0) =
    Real.pi / 3 * ((n l + (if l = j then (k : ℤ) else 0) : ℤ) : ℝ)
  by_cases h : l = j
  · simp only [if_pos h]; push_cast; ring
  · simp only [if_neg h]; push_cast; ring

theorem lam_large244 (n : Fin 3 → ℤ) (hn : ∃ l : Fin 3, 12 < |(n l : ℝ)|) :
    4 * Real.pi ≤ lam n := by
  obtain ⟨l, hl⟩ := hn
  have hp : (0:ℝ) < Real.pi / 3 := by positivity
  have hx : 4 * Real.pi ≤ |xi n l| := by
    rw [abs_xi244]
    have := mul_lt_mul_of_pos_left hl hp
    linarith
  have h0 : (0:ℝ) ≤ 4 * Real.pi := by positivity
  have hsq : (4 * Real.pi)^2 ≤ (xi n l)^2 := by
    nlinarith [sq_abs (xi n l), abs_nonneg (xi n l)]
  have hsum : (xi n l)^2 ≤ ∑ k : Fin 3, (xi n k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ l)
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem segment_radius244 (n : Fin 3 → ℤ) (hn : ∃ l : Fin 3, 12 < |(n l : ℝ)|)
    (j : Fin 3) :
    ∀ t : ℝ, t ∈ Set.Icc 0 (6 * (Real.pi / 3)) →
      lam n / 2 ≤ Real.sqrt (∑ k : Fin 3, (xi n k + (if k = j then t else 0))^2) := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  have hr : 4 * Real.pi ≤ lam n := lam_large244 n hn
  have hS0 : 0 ≤ ∑ k : Fin 3, (xi n k)^2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hr2 : (lam n)^2 = ∑ k : Fin 3, (xi n k)^2 := Real.sq_sqrt hS0
  have hxj := abs_le.mp (abs_xi_le_lam244 n j)
  rw [sum_shift_sq244]
  apply Real.le_sqrt_of_sq_le
  have h1 : 0 ≤ lam n / 2 - t := by linarith
  have h2 : 0 ≤ 3 * lam n / 2 - t := by linarith
  have h3 : 0 ≤ lam n + xi n j := by linarith [hxj.1]
  nlinarith [mul_nonneg h1 h2, mul_nonneg ht0 h3, hr2]

theorem weight_le_lam244 (n : Fin 3 → ℤ) (hn : n ≠ 0) :
    1 + ∑ l : Fin 3, |(n l : ℝ)| ≤ 12 / Real.pi * lam n := by
  have hl : ∀ l : Fin 3, Real.pi * |(n l : ℝ)| ≤ 3 * lam n := by
    intro l
    have hxl := abs_xi_le_lam244 n l
    rw [abs_xi244] at hxl
    linarith
  obtain ⟨l0, hl0⟩ : ∃ l, n l ≠ 0 := by
    by_contra h
    apply hn
    ext j
    simpa using not_exists.mp h j
  have h1 : (1:ℝ) ≤ |(n l0 : ℝ)| := by exact_mod_cast Int.one_le_abs hl0
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Fin.sum_univ_three, div_mul_eq_mul_div, le_div_iff₀ hpi]
  nlinarith [hl 0, hl 1, hl 2, hl l0, mul_le_mul_of_nonneg_left h1 hpi.le]

end Input3HRGuard
