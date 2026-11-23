import Input3EnergyKernelInteriorSmooth
import Input3CutDescent
import Input3CutSharpness
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

/-- Every original one-sided energy kernel field gains the full 443 cut
regularity in the prescribed open target-weight range. -/
theorem cutReg (k : ℕ) {lam : ℝ} (hl : -1≤lam) : KWCut443.CutReg k lam := by
  intro μ hμ h1 u hu
  exact Input3CutEnergy.cut_of_smooth hl (lt_of_le_of_lt hl hμ) h1 hu (kernel_smooth hl hu)

/-- The sharp all-period threshold for the original 443 predicate. -/
theorem cutReg_iff (k : ℕ) (lam : ℝ) : KWCut443.CutReg k lam ↔ -1≤lam := by
  constructor
  · intro h;by_contra! hb
    exact (Input3CutEnergyControls.below_critical k hb).2.2 h
  · exact cutReg k

end Input3InteriorSmooth
