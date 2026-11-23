import Input3InfiniteGreen

open GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump
open MWLitLprimePhysicalLinearMap772 MWLitCpackElaboration1201
open scoped Matrix
noncomputable section
namespace Input3InfiniteGreen

def tested (φ : Lattice → ℝ → ℂ) (a s b : ℝ) : M24 := fun k l =>
  -(∫ y in a..b, derivativeRead φ s k l y) -
    ∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * read 4 (fun n => φ n y) y s k l

theorem tested_eq {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) :
    tested φ a s b = horizontal (fun n => φ n s) 0 • (1 : M24) := by
  ext k l
  rw [tested, (green ha has hsb hb T k l).2.2, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem normal_packed (v : KWFmu370.St) :
    cR (KWXprimeU0.M 3) *ᵥ complexFlat (Cpack1201 v) = complexFlat v := by
  funext k
  rw [Cpack1201_apply]
  simp only [complexFlat, LinearEquiv.apply_symm_apply]
  exact ((Complex.ofRealHom.map_mulVec (MWLitSpModeContract784.cast24 (KWXprimeU0.M 3)) _ k).symm).trans
    (congrArg (fun x : Fin 24 → ℝ => (x k : ℂ))
      (MWLitSpModeOdeIffLphysSlabLean805.M3_mulVec_M3T (KWXprimeU0.flat v)))

/-- Actual 920 packed forcing and original 772 normal output matrix for the infinite class. -/
theorem packed_green {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) (v : KWFmu370.St) :
    cR (KWXprimeU0.M 3) *ᵥ (tested φ a s b *ᵥ complexFlat (Cpack1201 v)) =
      horizontal (fun n => φ n s) 0 • complexFlat v := by
  rw [tested_eq ha has hsb hb T, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    Matrix.mulVec_smul, normal_packed]

end Input3InfiniteGreen
