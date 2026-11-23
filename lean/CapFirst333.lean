import BgSmooth266
import A3TransverseSymmetry

set_option autoImplicit false
noncomputable section
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWAlignedAugmentedSource KWA3StaticSlices KWA3OutputL2
open KWA3TransverseSymmetry

namespace KWCapBound333

/-- Exactly the actual potential with its two background fields left free. -/
noncomputable def fibre (A P : Fields) (u : Value) : Value :=
  KWA3StaticTimeSplit.normalize
    (orderedRows A P (connectionValue u) (higgsValue u) 0 0)

theorem bracket_smul_right (a b : Vec) (c : ℝ) :
    bracket a (c • b) = c • bracket a b := by
  funext k
  fin_cases k <;> simp [bracket, Pi.smul_apply, smul_eq_mul] <;> ring

theorem bracket_smul_left (a b : Vec) (c : ℝ) :
    bracket (c • a) b = c • bracket a b := by
  funext k
  fin_cases k <;> simp [bracket, Pi.smul_apply, smul_eq_mul] <;> ring

theorem connection_smul (u : Value) (c : ℝ) :
    connectionValue (c • u) = c • connectionValue u := rfl

theorem higgs_smul (u : Value) (c : ℝ) :
    higgsValue (c • u) = c • higgsValue u := rfl

theorem cov_zero_smul (A a : Fields) (c : ℝ) (i j : Fin 4) :
    cov A (c • a) 0 i j = c • cov A a 0 i j := by
  simp only [cov, Pi.zero_apply, zero_add, Pi.smul_apply, bracket_smul_right]

theorem gaugeS_zero_smul (A P a b : Fields) (c : ℝ) :
    gaugeS A P (c • a) (c • b) 0 = c • gaugeS A P a b 0 := by
  simp only [gaugeS, cov_zero_smul, Pi.smul_apply, bracket_smul_right, smul_add]

/-- First discriminator: the equality remains Vec-valued until explicit projection. -/
theorem fibre_smul_row0 (A P : Fields) (c : ℝ) (u : Value) :
    fibre A P (c • u) 0 = c • fibre A P u 0 := by
  change gaugeS A P (connectionValue (c • u)) (higgsValue (c • u)) 0 =
    c • gaugeS A P (connectionValue u) (higgsValue u) 0
  rw [connection_smul, higgs_smul]
  exact gaugeS_zero_smul A P _ _ c

theorem fibre_smul_row0_coordinate (A P : Fields) (c : ℝ) (u : Value) (k : Fin 3) :
    fibre A P (c • u) 0 k = c * fibre A P u 0 k :=
  congrFun (fibre_smul_row0 A P c u) k

end KWCapBound333
