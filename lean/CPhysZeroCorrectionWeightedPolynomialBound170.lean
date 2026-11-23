import CPhysZeroCertificateBasis163
import CPhysZeroCorrectionBlock0PoleDivisibility165
import CPhysZeroCorrectionBlock1PoleDivisibility165
import CPhysZeroCorrectionBlock2PoleDivisibility165
import CPhysZeroCorrectionBlock3PoleDivisibility165
import CPhysZeroCorrectionBlock7PoleDivisibility165
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroCorrectionWeightedPolynomialBound170
open KWCPhys363

/-- Local pole weights on one `Fin 4` block: the kernel slot `0` carries `X - 1`,
every other slot carries `1`.  From the accepted double/row/column divisibilities,
the product of the two weights divides every entry of the block. -/
theorem block_weight_dvd (H : Matrix (Fin 4) (Fin 4) (Polynomial ℝ))
    (h00 : (Polynomial.X - 1 : Polynomial ℝ) ^ 2 ∣ H 0 0)
    (hrow : ∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial ℝ) ∣ H 0 i)
    (hcol : ∀ i : Fin 4, i ≠ 0 → (Polynomial.X - 1 : Polynomial ℝ) ∣ H i 0)
    (a c : Fin 4) :
    ((if a = 0 then Polynomial.X - 1 else 1 : Polynomial ℝ) *
      (if c = 0 then Polynomial.X - 1 else 1)) ∣ H a c := by
  by_cases ha : a = 0 <;> by_cases hc : c = 0
  · subst ha; subst hc
    rw [if_pos rfl, ← pow_two]
    exact h00
  · subst ha
    rw [if_pos rfl, if_neg hc, mul_one]
    exact hrow c hc
  · subst hc
    rw [if_neg ha, if_pos rfl, one_mul]
    exact hcol a ha
  · rw [if_neg ha, if_neg hc, one_mul]
    exact one_dvd _

/-- Compactness of `[0,1]`: if `D i * D j` divides `A i j` for all entries, one
constant bounds `|A i j (t)|` by `C * |D i (t)| * |D j (t)|` uniformly on `[0,1]`. -/
theorem entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (D : Fin n → Polynomial ℝ) (hA : ∀ i j, D i * D j ∣ A i j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ i j,
      |(A i j).eval t| ≤ C * |(D i).eval t| * |(D j).eval t| := by
  choose q hq using hA
  have hb : ∀ i j, ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(fun s : ℝ => (q i j).eval s) t‖ ≤ B := fun i j =>
    isCompact_Icc.exists_bound_of_continuousOn (q i j).continuous.continuousOn
  choose B hB using hb
  refine ⟨∑ i, ∑ j, |B i j|, by positivity, ?_⟩
  intro t ht0 ht1 i j
  have hle : |(q i j).eval t| ≤ ∑ i, ∑ j, |B i j| := by
    have h0 := hB i j t ⟨ht0, ht1⟩
    rw [Real.norm_eq_abs] at h0
    have h1 : |(q i j).eval t| ≤ |B i j| := h0.trans (le_abs_self _)
    have h2 : |B i j| ≤ ∑ j', |B i j'| :=
      Finset.single_le_sum (f := fun j' => |B i j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h3 : ∑ j', |B i j'| ≤ ∑ i', ∑ j', |B i' j'| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |B i' j'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
    linarith
  rw [hq i j, Polynomial.eval_mul, Polynomial.eval_mul, abs_mul, abs_mul]
  have hDi := abs_nonneg ((D i).eval t)
  have hDj := abs_nonneg ((D j).eval t)
  calc |(D i).eval t| * |(D j).eval t| * |(q i j).eval t|
      ≤ |(D i).eval t| * |(D j).eval t| * (∑ i, ∑ j, |B i j|) := by gcongr
    _ = (∑ i, ∑ j, |B i j|) * |(D i).eval t| * |(D j).eval t| := by ring

/-- Finite-dimensional Young step: an entrywise bound `|A i j| ≤ C d_i d_j`
controls the quadratic form by `C n Σ (d_i y_i)^2`. -/
theorem quadratic_bound {n : ℕ} (A : Fin n → Fin n → ℝ) (d : Fin n → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hd : ∀ i, 0 ≤ d i) (hA : ∀ i j, |A i j| ≤ C * d i * d j)
    (y : Fin n → ℝ) :
    |∑ i, ∑ j, y i * A i j * y j| ≤ (C * n) * ∑ i, (d i * y i) ^ 2 := by
  have key : ∀ i j, |y i * A i j * y j| ≤
      C / 2 * ((d i * y i) ^ 2 + (d j * y j) ^ 2) := by
    intro i j
    rw [abs_mul, abs_mul]
    have hyi := abs_nonneg (y i)
    have hyj := abs_nonneg (y j)
    have hdi := hd i
    have hdj := hd j
    have hAm : |y i| * |A i j| * |y j| ≤ |y i| * (C * d i * d j) * |y j| := by
      gcongr
      exact hA i j
    have hsq : (d i * |y i|) * (d j * |y j|) ≤
        ((d i * y i) ^ 2 + (d j * y j) ^ 2) / 2 := by
      have hs := sq_nonneg (d i * |y i| - d j * |y j|)
      have e1 : (d i * y i) ^ 2 = (d i * |y i|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      have e2 : (d j * y j) ^ 2 = (d j * |y j|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      rw [e1, e2]
      nlinarith
    calc |y i| * |A i j| * |y j| ≤ |y i| * (C * d i * d j) * |y j| := hAm
      _ = C * ((d i * |y i|) * (d j * |y j|)) := by ring
      _ ≤ C * (((d i * y i) ^ 2 + (d j * y j) ^ 2) / 2) := by gcongr
      _ = C / 2 * ((d i * y i) ^ 2 + (d j * y j) ^ 2) := by ring
  have hsum : ∑ i : Fin n, ∑ j : Fin n, C / 2 * ((d i * y i) ^ 2 + (d j * y j) ^ 2) =
      (C * n) * ∑ i, (d i * y i) ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  calc |∑ i, ∑ j, y i * A i j * y j| ≤ ∑ i, |∑ j, y i * A i j * y j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |y i * A i j * y j| :=
        Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, C / 2 * ((d i * y i) ^ 2 + (d j * y j) ^ 2) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => key i j))
    _ = (C * n) * ∑ i, (d i * y i) ^ 2 := hsum

/-- The weighted bound for any 24 × 24 polynomial matrix whose entries are divisible
by the product of the kernel pole weights `if ν i = 0 then X - 1 else 1`. -/
theorem weighted_bound_of_dvd (Hp : Matrix (Fin 24) (Fin 24) (Polynomial ℝ)) (ν : R24)
    (hdiv : ∀ i j, ((if ν i = 0 then Polynomial.X - 1 else 1 : Polynomial ℝ) *
      (if ν j = 0 then Polynomial.X - 1 else 1)) ∣ Hp i j) :
    ∃ M : ℝ, 0 < M ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : R24,
        |∑ i : Fin 24, ∑ j : Fin 24,
          y i * (Hp i j).eval t * y j| ≤
          M * ((1 - t) ^ 2 *
            (∑ i : Fin 24, if ν i = 0 then (y i) ^ 2 else 0) +
            (∑ i : Fin 24, if ν i = 0 then 0 else (y i) ^ 2)) := by
  obtain ⟨C, hC0, hC⟩ := entry_bound Hp
    (fun i => (if ν i = 0 then Polynomial.X - 1 else 1 : Polynomial ℝ)) hdiv
  refine ⟨C * 24 + 1, by positivity, ?_⟩
  intro t ht0 ht1 y
  have hq := quadratic_bound (fun i j => (Hp i j).eval t)
    (fun i => |(if ν i = 0 then Polynomial.X - 1 else 1 : Polynomial ℝ).eval t|) C hC0
    (fun i => abs_nonneg _) (fun i j => hC t ht0 ht1 i j) y
  have hw : ∑ i : Fin 24,
      (|(if ν i = 0 then Polynomial.X - 1 else 1 : Polynomial ℝ).eval t| * y i) ^ 2 =
      (1 - t) ^ 2 * (∑ i : Fin 24, if ν i = 0 then (y i) ^ 2 else 0) +
        (∑ i : Fin 24, if ν i = 0 then 0 else (y i) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : ν i = 0
    · rw [if_pos h, if_pos h, if_pos h, mul_pow, sq_abs, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one]
      ring
    · rw [if_neg h, if_neg h, if_neg h, Polynomial.eval_one, abs_one]
      ring
  have h24 : ((24 : ℕ) : ℝ) = 24 := by norm_num
  rw [hw, h24] at hq
  have hS : 0 ≤ (1 - t) ^ 2 * (∑ i : Fin 24, if ν i = 0 then (y i) ^ 2 else 0) +
      (∑ i : Fin 24, if ν i = 0 then 0 else (y i) ^ 2) := by
    have h1 : 0 ≤ ∑ i : Fin 24, (if ν i = 0 then (y i) ^ 2 else 0) :=
      Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
    have h2 : 0 ≤ ∑ i : Fin 24, (if ν i = 0 then 0 else (y i) ^ 2) :=
      Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
    positivity
  calc _ ≤ C * 24 * ((1 - t) ^ 2 * (∑ i : Fin 24, if ν i = 0 then (y i) ^ 2 else 0) +
        (∑ i : Fin 24, if ν i = 0 then 0 else (y i) ^ 2)) := hq
    _ ≤ _ := by nlinarith

/-- `nuR` vanishes exactly on the local block index `0`. -/
theorem nuR_zero_iff_local_zero :
    ∀ i : Fin 24, CPhysZeroCertificateBasis163.nuR i = 0 ↔
      (![0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3,
        0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3] : Fin 24 → Fin 4) i = 0 := by
  have hz : ∀ i : Fin 24, CPhysZeroCertificateBasis163.nuZ i = 0 ↔
      (![0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3,
        0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3] : Fin 24 → Fin 4) i = 0 := by
    decide +kernel
  intro i
  rw [CPhysZeroCertificateBasis163.nuR_cast, Function.comp_apply, Int.cast_eq_zero]
  exact hz i

theorem literal_weighted_correction_quadratic_bound :
    let H1 : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![CPhysZeroCorrectionBlock1PoleDivisibility165.h00, 0, 0, 0],
        ![0, (Polynomial.C (31/256 : ℝ) + Polynomial.X * (Polynomial.C (11/128 : ℝ) + Polynomial.X * (Polynomial.C (-1517/128 : ℝ) + Polynomial.X * (Polynomial.C (559/16 : ℝ) + Polynomial.X * (Polynomial.C (-3987/256 : ℝ) + Polynomial.X * (Polynomial.C (-8047/256 : ℝ) + Polynomial.X * (Polynomial.C (1355/128 : ℝ) + Polynomial.X * (Polynomial.C (1813/64 : ℝ) + Polynomial.X * (Polynomial.C (-1981/128 : ℝ) + Polynomial.X * 0))))))))), 0, 0],
        ![0, 0, 0, 0], ![0, 0, 0, 0]];
    let Hs : Fin 8 → Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![CPhysZeroCorrectionBlock0PoleDivisibility165.H0, H1,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H, H1,
        CPhysZeroCorrectionBlock7PoleDivisibility165.H7];
    let b : Fin 24 → Fin 8 :=
      ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3,
        4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7];
    let l : Fin 24 → Fin 4 :=
      ![0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3,
        0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3];
    let Hp : Matrix (Fin 24) (Fin 24) (Polynomial ℝ) :=
      fun i j => if b i = b j then Hs (b i) (l i) (l j) else 0;
    let ν : R24 := CPhysZeroCertificateBasis163.nuR;
    ∃ M : ℝ, 0 < M ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y : R24,
        |∑ i : Fin 24, ∑ j : Fin 24,
          y i * (Hp i j).eval t * y j| ≤
          M * ((1 - t) ^ 2 *
            (∑ i : Fin 24, if ν i = 0 then (y i) ^ 2 else 0) +
            (∑ i : Fin 24, if ν i = 0 then 0 else (y i) ^ 2)) := by
  intro H1 Hs b l Hp ν
  obtain ⟨_, d0, r0, c0⟩ := CPhysZeroCorrectionBlock0PoleDivisibility165.literal_H0_pole_divisibility
  obtain ⟨_, d1, r1, c1⟩ := CPhysZeroCorrectionBlock1PoleDivisibility165.literal_H1_pole_divisibility
  obtain ⟨_, d2, r2, c2⟩ := CPhysZeroCorrectionBlock2PoleDivisibility165.literal_H2_pole_divisibility
  obtain ⟨_, d3, r3, c3⟩ := CPhysZeroCorrectionBlock3PoleDivisibility165.literal_H3_pole_divisibility
  obtain ⟨_, d7, r7, c7⟩ := CPhysZeroCorrectionBlock7PoleDivisibility165.literal_H7_pole_divisibility
  have hB0 := block_weight_dvd CPhysZeroCorrectionBlock0PoleDivisibility165.H0 d0 r0 c0
  have hB1 := block_weight_dvd H1 d1 r1 c1
  have hB2 := block_weight_dvd CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH d2 r2 c2
  have hB3 := block_weight_dvd CPhysZeroCorrectionBlock3PoleDivisibility165.H d3 r3 c3
  have hB7 := block_weight_dvd CPhysZeroCorrectionBlock7PoleDivisibility165.H7 d7 r7 c7
  have hblock : ∀ (k : Fin 8) (a c : Fin 4),
      ((if a = 0 then Polynomial.X - 1 else 1 : Polynomial ℝ) *
        (if c = 0 then Polynomial.X - 1 else 1)) ∣ Hs k a c := by
    intro k a c
    fin_cases k
    exacts [hB0 a c, hB1 a c, hB2 a c, hB3 a c, hB2 a c, hB3 a c, hB1 a c, hB7 a c]
  have hν : ∀ i : Fin 24, ν i = 0 ↔ l i = 0 := nuR_zero_iff_local_zero
  have hw : ∀ m : Fin 24, (if ν m = 0 then Polynomial.X - 1 else 1 : Polynomial ℝ) =
      (if l m = 0 then Polynomial.X - 1 else 1) := fun m => if_congr (hν m) rfl rfl
  apply weighted_bound_of_dvd Hp ν
  intro i j
  show _ ∣ (if b i = b j then Hs (b i) (l i) (l j) else 0)
  by_cases hbij : b i = b j
  · rw [if_pos hbij, hw i, hw j]
    exact hblock (b i) (l i) (l j)
  · rw [if_neg hbij]
    exact dvd_zero _
end CPhysZeroCorrectionWeightedPolynomialBound170
