import CPhysOriginalGraphBound237
import CPhysRiccatiMassBound162
import CPhysConjugateEnergy013
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped BigOperators ENNReal Matrix
namespace CPhysLow074ConditionalSigned237

/-- The numerical absorption step works even for infinite energies. -/
theorem energy_budget_join (b mass : ℝ≥0∞) (hmass : mass ≤ b) :
    ENNReal.ofReal (5 : ℝ) * b + ENNReal.ofReal (69 : ℝ) * mass ≤
      ENNReal.ofReal (74 : ℝ) * b := by
  calc
    _ ≤ ENNReal.ofReal (5 : ℝ) * b + ENNReal.ofReal (69 : ℝ) * b :=
      add_le_add_left (mul_le_mul_left' hmass _) _
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

theorem literal_low074_signed_of_residual
    (hPos : ∀ (m : ℤ), m = 2 ∨ m = 3 →
      let B : ℝ → Mat24 := fun u => (M u).transpose * C u;
      let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
        (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24);
      let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
        (R u i j : ℂ) + Complex.I * (m : ℂ) * (B u i j : ℂ);
      let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
      let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
        fun u => (s u : ℂ) • (Xc * Z u);
      let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
        fun u i j => deriv (fun v : ℝ => K v i j) u;
      let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
      let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
        (m : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • Gc;
      let Residual : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u =>
        (Z u).conjTranspose * Z u - Kp u +
          ((1 / (4 * u ^ 2) + 3 / 4 : ℝ) : ℂ) • 1 +
          (2 : ℂ) • Mn - ((u ^ 2 / p u : ℝ) : ℂ) • (Mn * Mn);
      ∀ u : ℝ, 0 < u → u < 1 → ∀ x : C24,
        square x ≤ (∑ i : Fin 24, ∑ j : Fin 24,
          star (x i) * Residual u i j * x j).re)
    (n : ℤ) (hn : |n| = 2 ∨ |n| = 3) :
    KWMW43Channels.ChanBound1 KWCPhys363.c_phys (74 : ℝ) n := by
  have hpositive : ∀ m : ℤ, m = 2 ∨ m = 3 →
      KWMW43Channels.ChanBound1 KWCPhys363.c_phys (74 : ℝ) m := by
    intro m hm
    have hm0 : m ≠ 0 := by rcases hm with h | h <;> omega
    change ∀ g : P, Dn m g → An m g ≤ ENNReal.ofReal (74 : ℝ) * Bn m g
    intro g hg
    have hmass := CPhysRiccatiMassBound162.literal_residual_mass_bound m g hg (hPos m hm)
    exact le_trans (CPhysOriginalGraphBound237.literal_original_graph_bound m hm0 g hg)
      (energy_budget_join (Bn m g) _ hmass)
  exact KWCPhysConjugateEnergy013.signed_two_three
    (hpositive 2 (Or.inl rfl)) (hpositive 3 (Or.inr rfl)) n hn

end CPhysLow074ConditionalSigned237
