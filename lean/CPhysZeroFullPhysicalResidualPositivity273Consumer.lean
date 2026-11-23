import CPhysZeroFullPhysicalResidualPositivity273
import Zex606
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroFullPhysicalResidualPositivity273Consumer

/-- Statement fidelity: the frozen STATEMENT.lean header, elaborated afresh from its literal
text (same imports and opens), is proved by the delivered theorem. -/
theorem statement_fidelity :
    let ε : ℝ := 1 / 100;
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u;
    let R : ℝ → Mat24 := fun u =>
      B u * (G + (a u) • L) + (M u).transpose * V0 u - (1 / 2 : ℝ) • 1;
    let K : ℝ → Mat24 := fun u => (s u) • (X * R u);
    let Kp : ℝ → Mat24 := fun u i j => deriv (fun v => K v i j) u;
    let Qcorr : ℝ → Mat24 := CPhysZeroFixedCorrection169Application.fixedQ;
    let Qp : ℝ → Mat24 := fun u i j => deriv (fun v => Qcorr v i j) u;
    let V : ℝ → Mat24 := fun u =>
      (1 / 4 + 1 / u ^ 2 : ℝ) • (1 : Mat24) + (p u)⁻¹ • (G.transpose * G);
    let U : ℝ → Mat24 := fun u =>
      (R u).transpose * R u - Kp u - ε • V u - Qp u;
    let E : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun u i j =>
      Fin.addCases
        (fun ri : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (((1 - ε) * p u) • (1 : Mat24)) ri q)
          (fun q : Fin 24 => -(Qcorr u ri q)) j)
        (fun ri : Fin 24 => Fin.addCases
          (fun q : Fin 24 => -(Qcorr u ri q))
          (fun q : Fin 24 => U u ri q) j) i;
    ∀ u : ℝ, 0 < u → u < 1 → ∀ x : Fin (24 + 24) → ℝ,
      0 ≤ ∑ i : Fin (24 + 24), x i * ((E u).mulVec x) i :=
  CPhysZeroFullPhysicalResidualPositivity273.literal_zero_full_physical_residual_psd

-- Syntactic statement check (not merely defeq): ConstantInfo.type of the delivered theorem
-- versus the freshly elaborated copy above, compared with Expr `==`. Fails the build if false.
run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← Lean.getEnv
  let some ci := env.find?
      ``CPhysZeroFullPhysicalResidualPositivity273.literal_zero_full_physical_residual_psd
    | throwError "delivered theorem missing"
  let some cj := env.find? ``statement_fidelity
    | throwError "statement_fidelity missing"
  if ci.type == cj.type then
    Lean.logInfo "STATEMENT-TYPE-EQ: true (Expr ==)"
  else
    throwError "STATEMENT-TYPE-EQ: false"

/-- Consumer seam: accepted ZEX (`literal_zero_bound_of_fixed_coupled_psd`) applied to the
delivered PSD theorem yields the literal ZeroBound with constant 10. -/
theorem zero_bound_ten : KWMW43Channels.ZeroBound c_phys (10 : ℝ) :=
  CPhysRealZeroFixedMultiplierExhaustion184.literal_zero_bound_of_fixed_coupled_psd
    CPhysZeroFullPhysicalResidualPositivity273.literal_zero_full_physical_residual_psd

end CPhysZeroFullPhysicalResidualPositivity273Consumer
