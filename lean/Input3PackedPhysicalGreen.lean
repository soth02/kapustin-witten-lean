import Input3FiniteCharacterGreen
import MWLitCpackElaboration1201
import MWLitSpModeOdeIffLphysSlabLean805Mat

open GmOffDiagSym159 Input3SeparatedKernel
open MWLitLprimePhysicalLinearMap772 MWLitCpackElaboration1201
open scoped Matrix
noncomputable section

namespace Input3ModeJump

private theorem flat_normal (v : KWFmu370.St) :
    KWXprimeU0.flat (Jop (Mop 3 v)) =
      MWLitSpModeContract784.cast24 (KWXprimeU0.M 3) *ᵥ KWXprimeU0.flat v := by
  rw [Jop_apply]
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The actual 920 forcing pack (Lean 1201) is a right inverse to the original
    772 principal normal map followed by 772's output packing. -/
theorem normal_unpack (v : KWFmu370.St) : Jop (Mop 3 (Cpack1201 v)) = v := by
  apply KWXprimeU0.flat.injective
  rw [flat_normal, Cpack1201_apply, LinearEquiv.apply_symm_apply]
  exact MWLitSpModeOdeIffLphysSlabLean805.M3_mulVec_M3T (KWXprimeU0.flat v)

def complexFlat (v : KWFmu370.St) (k : Fin 24) : ℂ := (KWXprimeU0.flat v k : ℝ)

private theorem normal_complex (v : KWFmu370.St) :
    cR (KWXprimeU0.M 3) *ᵥ complexFlat v = complexFlat (Jop (Mop 3 v)) := by
  funext k
  unfold complexFlat
  rw [flat_normal]
  exact (Complex.ofRealHom.map_mulVec (MWLitSpModeContract784.cast24 (KWXprimeU0.M 3))
    (KWXprimeU0.flat v) k).symm

/-- The matrix of weak physical cube pairings after subtracting the regular vertical row. -/
def testedMatrix (S : Finset Lattice) (φ : Lattice → ℝ → ℂ) (a s b : ℝ) : M24 :=
  fun k l => -(∫ y in a..b, polynomialRead S (fun n => deriv (φ n)) 0 s k l y) -
    ∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * polynomialRead S φ 4 s k l y

theorem testedMatrix_eq (S : Finset Lattice) (φ : Lattice → ℝ → ℂ)
    {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b ≤ 4)
    (hφ : ∀ n ∈ S, ContDiff ℝ 1 (φ n)) (hφa : ∀ n ∈ S, φ n a = 0) (hφb : ∀ n ∈ S, φ n b = 0) :
    testedMatrix S φ a s b = polynomial S (fun n => φ n s) 0 • (1 : M24) := by
  ext k l
  rw [Matrix.smul_apply, smul_eq_mul, testedMatrix, finite_fourier_green S φ ha has hsb hb k l hφ hφa hφb]
  ring

/-- For the actual finite physical Fourier test, contracting the source columns with
    the 920 forcing pack and applying the 772 normal output gives the original datum. -/
theorem packed_physical_green (S : Finset Lattice) (φ : Lattice → ℝ → ℂ)
    {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b ≤ 4)
    (hφ : ∀ n ∈ S, ContDiff ℝ 1 (φ n)) (hφa : ∀ n ∈ S, φ n a = 0) (hφb : ∀ n ∈ S, φ n b = 0)
    (v : KWFmu370.St) :
    cR (KWXprimeU0.M 3) *ᵥ (testedMatrix S φ a s b *ᵥ complexFlat (Cpack1201 v)) =
      polynomial S (fun n => φ n s) 0 • complexFlat v := by
  rw [testedMatrix_eq S φ ha has hsb hb hφ hφa hφb, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec, Matrix.mulVec_smul, normal_complex, normal_unpack]

end Input3ModeJump
