import StaticKWDerivatives

/-! Actual full Cartesian KW reconstruction, using canonical coordinate
derivatives of U. The mixed commutations and holomorphicity remain explicit.
No existence or boundary theorem is asserted. -/
noncomputable section
namespace KWStaticKWReconstruction
open KWStaticKWAlgebra KWStaticKWDerivatives

abbrev Field := Point → Fields

def derivatives (A : Field) (p : Point) : Jets :=
  fun axis i k => coordDeriv (fun q => A q i k) p axis

/-- The unrestricted full coordinate equations, including negative divergence. -/
def FullKW (A Phi : Field) (p : Point) : Prop :=
  (∀ i j, kwRow (A p) (Phi p) (derivatives A p) (derivatives Phi p) i j = 0) ∧
    codivergence (A p) (Phi p) (derivatives Phi p) = 0

def gradient (U : Point → ℝ) (j : Fin 3) (p : Point) : ℝ :=
  coordDeriv U p j.succ

def laplacian (U : Point → ℝ) (p : Point) : ℝ :=
  coordDeriv (gradient U 0) p 1 + coordDeriv (gradient U 1) p 2 +
    coordDeriv (gradient U 2) p 3

def scalarResidual (U Pr Pi : Point → ℝ) (p : Point) : ℝ :=
  laplacian U p + (Pr p^2+Pi p^2)*Real.exp (-2*U p)

def connection (U : Point → ℝ) : Field := reconstructedA (gradient U)
def higgs (U Pr Pi : Point → ℝ) : Field := reconstructedPhi U Pr Pi (gradient U)

theorem laplacian_eq_trace (U Pr Pi : Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi (gradient U) p J pxr pxi pwr pwi) :
    laplacian U p = J 0 0+J 1 1+J 2 2 := by
  have h0 := gradient_coordDeriv U Pr Pi (gradient U) p J pxr pxi pwr pwi hj 0 0
  have h1 := gradient_coordDeriv U Pr Pi (gradient U) p J pxr pxi pwr pwi hj 1 1
  have h2 := gradient_coordDeriv U Pr Pi (gradient U) p J pxr pxi pwr pwi hj 2 2
  simpa [laplacian] using congrArg₂ (fun a b : ℝ => a+b) (congrArg₂ (fun a b : ℝ => a+b) h0 h1) h2

theorem scalarJet_eq_residual (U Pr Pi : Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi (gradient U) p J pxr pxi pwr pwi) :
    scalarJet (Real.exp (-U p)) (Pr p) (Pi p) J = scalarResidual U Pr Pi p := by
  have he : (Real.exp (-U p))^2 = Real.exp (-2*U p) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold scalarResidual
  rw [laplacian_eq_trace U Pr Pi p J pxr pxi pwr pwi hj]
  simp only [scalarJet, he]
  ring

theorem actual_kw12 (U Pr Pi : Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi (gradient U) p J pxr pxi pwr pwi) :
    kwRow (connection U p) (higgs U Pr Pi p)
      (derivatives (connection U) p) (derivatives (higgs U Pr Pi) p) 1 2 =
      ![-scalarResidual U Pr Pi p,0,0] := by
  change kwRow (reconstructedA (gradient U) p) (reconstructedPhi U Pr Pi (gradient U) p)
    (actualDA (gradient U) p) (actualDPhi U Pr Pi (gradient U) p) 1 2 = _
  rw [actualDA_eq U Pr Pi (gradient U) p J pxr pxi pwr pwi hj,
    actualDPhi_eq U Pr Pi (gradient U) p J pxr pxi pwr pwi hj]
  rw [reconstructedA, reconstructedPhi, static_kw12,
    scalarJet_eq_residual U Pr Pi p J pxr pxi pwr pwi hj]

theorem reconstruction_solves (U Pr Pi : Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi (gradient U) p J pxr pxi pwr pwi)
    (hcr1 : pwr = -pxi) (hcr2 : pwi = pxr)
    (hmx : J 2 0 = J 0 2) (hmw : J 2 1 = J 1 2)
    (hs : scalarResidual U Pr Pi p = 0) :
    FullKW (connection U) (higgs U Pr Pi) p := by
  change (∀ i j, kwRow (reconstructedA (gradient U) p)
    (reconstructedPhi U Pr Pi (gradient U) p) (actualDA (gradient U) p)
    (actualDPhi U Pr Pi (gradient U) p) i j = 0) ∧
    codivergence (reconstructedA (gradient U) p) (reconstructedPhi U Pr Pi (gradient U) p)
      (actualDPhi U Pr Pi (gradient U) p) = 0
  rw [actualDA_eq U Pr Pi (gradient U) p J pxr pxi pwr pwi hj,
    actualDPhi_eq U Pr Pi (gradient U) p J pxr pxi pwr pwi hj]
  apply static_shell (Real.exp (-U p)) (Pr p) (Pi p) (fun j => gradient U j p)
    J pxr pxi pwr pwi hcr1 hcr2 hmx hmw
  rw [scalarJet_eq_residual U Pr Pi p J pxr pxi pwr pwi hj]
  exact hs

theorem reconstruction_iff (U Pr Pi : Point → ℝ) (p : Point)
    (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi (gradient U) p J pxr pxi pwr pwi)
    (hcr1 : pwr = -pxi) (hcr2 : pwi = pxr)
    (hmx : J 2 0 = J 0 2) (hmw : J 2 1 = J 1 2) :
    FullKW (connection U) (higgs U Pr Pi) p ↔ scalarResidual U Pr Pi p = 0 := by
  constructor
  · intro h
    have hr := h.1 1 2
    rw [actual_kw12 U Pr Pi p J pxr pxi pwr pwi hj] at hr
    have hv := congrFun hr 0
    simpa using hv
  · exact reconstruction_solves U Pr Pi p J pxr pxi pwr pwi hj hcr1 hcr2 hmx hmw

end KWStaticKWReconstruction
