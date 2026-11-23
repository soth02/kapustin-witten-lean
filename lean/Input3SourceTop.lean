import Input3SourceHeight
import GmLatticeHelpers213

open GmOffDiagSym159 Input3SeparatedKernel Input3Clifford
open MWLitFibreSpectralProjectors149
set_option autoImplicit false
noncomputable section

namespace Input3SourceHeight

theorem Ec_mul (a b : ℤ) : Ec a * Ec b = if a = b then Ec a else 0 := by
  change castQ (P149 a) * castQ (P149 b) = _
  rw [← map_mul, P149_mul]
  split <;> simp_all
  rfl

theorem positive_matrix : cR KWXprimeU0.PiCoord = Ec 1 + Ec 2 := by
  rw [← MWLitModeSpectralResolution856.positive_projection, cR_add]
  rfl

theorem Ec_positive_matrix (a : ℕ) (ha : a = 1 ∨ a = 2) :
    Ec a * cR KWXprimeU0.PiCoord = Ec a := by
  rcases ha with rfl | rfl <;> simp [positive_matrix, mul_add, Ec_mul]

theorem qa_cancels (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a = 1 ∨ a = 2) (b : ℝ) :
    -(b * Vp a (lam n * 4)) + b * Rp a (lam n * 4) * qa a (lam n) = 0 := by
  let z := 4 * lam n
  have hz : 1 ≤ z := by
    dsimp [z]
    linarith [GmLatticeValues213.lattice_radius n hn]
  have hR : 0 < Rp a z := by
    rcases ha with rfl | rfl
    · exact Real.sinh_pos_iff.mpr (by linarith)
    · change 0 < Real.cosh z - Real.sinh z / z
      apply sub_pos.mpr
      apply (div_lt_iff₀ (by linarith : 0 < z)).mpr
      exact (Real.sinh_lt_cosh z).trans_le (le_mul_of_one_le_right (Real.cosh_pos _).le hz)
  rw [mul_comm (lam n) 4]
  change -(b * Vp a z) + b * Rp a z * (Vp a z / Rp a z) = 0
  field_simp [hR.ne']
  ring

theorem block_top (n : Lattice) (hn : n ≠ 0) (a : ℕ) (ha : a = 1 ∨ a = 2) (y : ℝ) :
    kMinusBlk n a y 4 * cR KWXprimeU0.PiCoord = kMinusBlk n a y 4 := by
  have he := Ec_positive_matrix a ha
  have hT : (Tn n * Ec a) * cR KWXprimeU0.PiCoord = Tn n * Ec a := by
    rw [mul_assoc, he]
  simp only [kMinusBlk, qa_cancels n hn a ha, blk, Complex.ofReal_zero, zero_smul, add_zero,
    add_mul, Matrix.smul_mul, he, hT]

/-- The literal boundary projector on the right, including the zero frequency. -/
theorem kMinus_top (n : Lattice) (y : ℝ) :
    kMinus n y 4 = kMinus n y 4 * cR KWXprimeU0.PiCoord := by
  by_cases hn : n = 0
  · subst n
    have h1 : Ec 1 * cR KWXprimeU0.PiCoord = Ec 1 := Ec_positive_matrix 1 (Or.inl rfl)
    have h2 : Ec 2 * cR KWXprimeU0.PiCoord = Ec 2 := Ec_positive_matrix 2 (Or.inr rfl)
    rw [kMinus_zero, neg_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, h1, h2]
  · simp only [kMinus, hn, if_false, add_mul, block_top n hn 1 (Or.inl rfl),
      block_top n hn 2 (Or.inr rfl)]

theorem kMinus_top_kills (n : Lattice) (y : ℝ) (u : Fin 24 → ℂ)
    (hu : (cR KWXprimeU0.PiCoord).mulVec u = 0) :
    (kMinus n y 4).mulVec u = 0 := by
  rw [kMinus_top n y, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]

end Input3SourceHeight
