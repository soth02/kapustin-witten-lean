import Input3ValueEnvelope
import GmLatticeSummable246
import Mathlib.Analysis.NormedSpace.FunctionSeries

open Input3SeparatedKernel Filter Set
open scoped BigOperators
set_option autoImplicit false
noncomputable section

namespace Input3UniformModes

noncomputable def weight (n : Lattice) : ℝ := 1 + ∑ j : Fin 3, |(n j : ℝ)|

theorem weight_pos (n : Lattice) : 0 < weight n := by unfold weight; positivity

/-- Weighted ℓ¹ tests give uniform, absolutely convergent spectral pairings
across the whole closed band, including equal heights. -/
theorem test_series (c : ℝ) (hc : 0 < c) (hc2 : c < 2) (i : Fin 5) (k l : Fin 24)
    (φ : Lattice → ℝ × ℝ → ℂ) (u : Lattice → ℝ)
    (hu : Summable (fun n => weight n * u n))
    (hφ : ∀ n p, p ∈ Icc c (4-c) ×ˢ Icc c (4-c) → ‖φ n p‖ ≤ u n) :
    let f := fun n (p : ℝ × ℝ) => coeff i p.1 p.2 n k l * φ n p
    (∀ p ∈ Icc c (4-c) ×ˢ Icc c (4-c), Summable (fun n => ‖f n p‖)) ∧
      TendstoUniformlyOn (fun F : Finset Lattice => fun p => ∑ n ∈ F, f n p)
        (fun p => ∑' n, f n p) atTop (Icc c (4-c) ×ˢ Icc c (4-c)) := by
  intro f
  obtain ⟨C,hC,hB⟩ := entry_growth c hc hc2
  have hsum := hu.mul_left C
  have hb (n : Lattice) (p : ℝ × ℝ) (hp : p ∈ Icc c (4-c) ×ˢ Icc c (4-c)) :
      ‖f n p‖ ≤ C * (weight n * u n) := by
    have h := hB i p.1 p.2 hp.1.1 hp.1.2 hp.2.1 hp.2.2 n k l
    dsimp only [f]
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul h (hφ n p hp) (norm_nonneg _) (mul_nonneg hC.le (weight_pos n).le)
  exact ⟨fun p hp => Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hb n p hp) hsum,
    tendstoUniformlyOn_tsum hsum hb⟩

/-- Sixth-order inverse-power decay suffices for the five literal rows in dimension three. -/
theorem sixth_order_test (c : ℝ) (hc : 0 < c) (hc2 : c < 2) (i : Fin 5) (k l : Fin 24)
    (φ : Lattice → ℝ × ℝ → ℂ) (M : ℝ)
    (hφ : ∀ n p, p ∈ Icc c (4-c) ×ˢ Icc c (4-c) → ‖φ n p‖ ≤ M * weight n ^ (-6 : ℤ)) :
    let f := fun n (p : ℝ × ℝ) => coeff i p.1 p.2 n k l * φ n p
    (∀ p ∈ Icc c (4-c) ×ˢ Icc c (4-c), Summable (fun n => ‖f n p‖)) ∧
      TendstoUniformlyOn (fun F : Finset Lattice => fun p => ∑ n ∈ F, f n p)
        (fun p => ∑' n, f n p) atTop (Icc c (4-c) ×ˢ Icc c (4-c)) := by
  apply test_series c hc hc2 i k l φ _ _ hφ
  apply (GmLatticeSummable246.weight_summable246.mul_left M).congr
  intro n
  change M * weight n ^ (-5 : ℤ) = weight n * (M * weight n ^ (-6 : ℤ))
  rw [show (-5:ℤ) = 1 + (-6) by norm_num, zpow_add₀ (weight_pos n).ne', zpow_one]
  ring

end Input3UniformModes
