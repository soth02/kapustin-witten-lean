import GmLatticeHelpers213
import GmMatrixNorm211
import GmOffDiagSym159
set_option autoImplicit false
namespace GmLatticeValues213
open GmOffDiagSym159 GmAffineEntrySumNorm1301
theorem nonzero_lattice_rows213 :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ n : Fin 3 → ℤ, n ≠ 0 →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
      ∀ b : Bool, (if b then s ≤ y else y ≤ s) →
      ∀ i : Fin 5,
        let K := if b then kPlus n y s else kMinus n y s
        let X := mult i K n y
        let B := C * lam n * Real.exp (-(|y - s| * lam n) / 2)
        N X ≤ B ∧
          (letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
            Matrix.linftyOpNormedAddCommGroup;
            ‖X‖ ≤ B) ∧
          (letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℝ) :=
            Matrix.linftyOpNormedAddCommGroup;
            ‖X.map Complex.re‖ ≤ B) := by
  intro c hc hc2
  obtain ⟨Cb, hCb, h⟩ := block_values c hc hc2
  refine ⟨2*Cb, mul_pos (by norm_num) hCb, ?_⟩
  intro n hn y s hy hy' hs hs' b hb i
  dsimp only
  have h1 := h 1 (Or.inl rfl) y s hy hy' hs hs' b hb n hn i
  have h2 := h 2 (Or.inr rfl) y s hy hy' hs hs' b hb n hn i
  have hid : (if b then kPlus n y s else kMinus n y s) =
      (if b then kPlusBlk n 1 y s else kMinusBlk n 1 y s) +
      (if b then kPlusBlk n 2 y s else kMinusBlk n 2 y s) := by
    cases b <;> simp [kPlus, kMinus, hn]
  have hN : N (mult i (if b then kPlus n y s else kMinus n y s) n y) ≤
      (2*Cb) * lam n * Real.exp (-(|y-s| * lam n)/2) := by
    rw [hid, mult_add]
    exact (N_add _ _).trans (by linarith)
  exact ⟨hN, (GmMatrixNorm211.complex_linfty_le_entrysum211 _).trans hN,
    (GmMatrixNorm211.real_part_linfty_le_entrysum211 _).trans hN⟩
end GmLatticeValues213

