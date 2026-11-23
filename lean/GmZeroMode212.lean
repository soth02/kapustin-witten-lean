import GmOffDiagSym159
import GmMatrixNorm211
set_option autoImplicit false
namespace GmZeroMode212
open GmOffDiagSym159 GmAffineEntrySumNorm1301

noncomputable def E : ℝ := N (Ec (-2)) + N (Ec (-1)) + N (Ec 1) + N (Ec 2)

theorem E_nonneg : 0 ≤ E := by
  exact add_nonneg (add_nonneg (add_nonneg (N_nonneg _) (N_nonneg _))
    (N_nonneg _)) (N_nonneg _)

theorem two_terms (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (A B : M24) :
    N ((r : ℂ) • A + ((r ^ 2 : ℝ) : ℂ) • B) ≤ N A + N B := by
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr21 : r ^ 2 ≤ 1 := by nlinarith
  calc
    _ ≤ N ((r : ℂ) • A) + N (((r ^ 2 : ℝ) : ℂ) • B) := N_add _ _
    _ = r * N A + r ^ 2 * N B := by
      rw [N_smul, N_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hr2]
    _ ≤ N A + N B := by
      have hA := mul_le_mul_of_nonneg_right hr1 (N_nonneg A)
      have hB := mul_le_mul_of_nonneg_right hr21 (N_nonneg B)
      nlinarith

theorem N_neg (K : M24) : N (-K) = N K := by
  simp only [N, Matrix.neg_apply, norm_neg]

theorem kernel_bound (b : Bool) (y s : ℝ) (hy : 0 < y) (hs : 0 < s)
    (hb : if b then s ≤ y else y ≤ s) :
    N (if b then kPlus 0 y s else kMinus 0 y s) ≤ E := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
    rw [kMinus_zero, N_neg]
    have h := two_terms (y / s) (le_of_lt (div_pos hy hs))
      ((div_le_one hs).mpr hb) (Ec 1) (Ec 2)
    have h1 := N_nonneg (Ec (-1))
    have h2 := N_nonneg (Ec (-2))
    unfold E
    linarith
  · simp only [↓reduceIte] at hb ⊢
    rw [kPlus_zero]
    have h := two_terms (s / y) (le_of_lt (div_pos hs hy))
      ((div_le_one hy).mpr hb) (Ec (-1)) (Ec (-2))
    have h1 := N_nonneg (Ec 1)
    have h2 := N_nonneg (Ec 2)
    unfold E
    linarith

theorem Hn_zero : Hn 0 = 0 := by
  simp [Hn, xi]

theorem mult_bound (i : Fin 5) (K : M24) (y : ℝ) (hK : N K ≤ E) :
    N (mult i K 0 y) ≤ (1 + N Ac) * E := by
  have hE := E_nonneg
  have hA := N_nonneg Ac
  have h0 : E ≤ (1 + N Ac) * E := by nlinarith
  have h4 : N Ac * E ≤ (1 + N Ac) * E := by nlinarith
  fin_cases i
  · simpa [mult] using hK.trans h0
  · simpa [mult, xi, N] using (le_trans hE h0)
  · simpa [mult, xi, N] using (le_trans hE h0)
  · simpa [mult, xi, N] using (le_trans hE h0)
  · simpa [mult, Hn_zero] using
      (N_mul Ac K).trans ((mul_le_mul_of_nonneg_left hK hA).trans h4)

theorem zero_mode_rows212 (b : Bool) (i : Fin 5) (y s : ℝ)
    (hy : 0 < y) (hs : 0 < s)
    (hb : if b then s ≤ y else y ≤ s) :
    let K := if b then kPlus 0 y s else kMinus 0 y s
    let X := mult i K 0 y
    let Z := (1 + N Ac) * (N (Ec (-2)) + N (Ec (-1)) + N (Ec 1) + N (Ec 2))
    N X ≤ Z ∧
      (letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
        Matrix.linftyOpNormedAddCommGroup;
        ‖X‖ ≤ Z) ∧
      (letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℝ) :=
        Matrix.linftyOpNormedAddCommGroup;
        ‖X.map Complex.re‖ ≤ Z) := by
  dsimp only
  have h := mult_bound i _ y (kernel_bound b y s hy hs hb)
  exact ⟨h, (GmMatrixNorm211.complex_linfty_le_entrysum211 _).trans h,
    (GmMatrixNorm211.real_part_linfty_le_entrysum211 _).trans h⟩
end GmZeroMode212
