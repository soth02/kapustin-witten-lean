import GmAffineEntrySumNorm1301
import Mathlib.Analysis.Matrix
set_option autoImplicit false
namespace GmMatrixNorm211
theorem complex_linfty_le_entrysum211 (X : Matrix (Fin 24) (Fin 24) ℂ) :
    letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
      Matrix.linftyOpNormedAddCommGroup;
    ‖X‖ ≤ GmAffineEntrySumNorm1301.N X := by
  letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
    Matrix.linftyOpNormedAddCommGroup
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup fun p : Fin 24 => ∑ q, ‖X p q‖₊ : NNReal) : ℝ) ≤ _
  have h : (Finset.univ.sup fun p : Fin 24 => ∑ q, ‖X p q‖₊) ≤
      (⟨GmAffineEntrySumNorm1301.N X, GmAffineEntrySumNorm1301.N_nonneg X⟩ : NNReal) := by
    apply Finset.sup_le
    intro p _
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_sum, coe_nnnorm] using GmAffineEntrySumNorm1301.row_le X p
  exact NNReal.coe_le_coe.mpr h

theorem real_part_linfty_le_entrysum211 (X : Matrix (Fin 24) (Fin 24) ℂ) :
    letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℝ) :=
      Matrix.linftyOpNormedAddCommGroup;
    ‖X.map Complex.re‖ ≤ GmAffineEntrySumNorm1301.N X := by
  letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℝ) :=
    Matrix.linftyOpNormedAddCommGroup
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun p : Fin 24 => ∑ q, ‖(X.map Complex.re) p q‖₊) ≤
      (⟨GmAffineEntrySumNorm1301.N X, GmAffineEntrySumNorm1301.N_nonneg X⟩ : NNReal) := by
    apply Finset.sup_le
    intro p _
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum, coe_nnnorm]
    calc
      _ ≤ ∑ q, ‖X p q‖ := Finset.sum_le_sum (fun q _ => Complex.abs_re_le_norm (X p q))
      _ ≤ _ := GmAffineEntrySumNorm1301.row_le X p
  exact NNReal.coe_le_coe.mpr h
end GmMatrixNorm211