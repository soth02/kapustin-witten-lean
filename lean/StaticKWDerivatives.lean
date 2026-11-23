import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import StaticKWAlgebra

/-! Actual coordinate derivatives of static reconstruction coefficients.
All coordinate witnesses refer to ordinary one-variable derivatives.
The point is fixed only when a theorem is applied. -/
noncomputable section
namespace KWStaticKWDerivatives

abbrev Point := Fin 4 → ℝ

def slice (f : Point → ℝ) (p : Point) (axis : Fin 4) (s : ℝ) : ℝ :=
  f (Function.update p axis s)

def coordDeriv (f : Point → ℝ) (p : Point) (axis : Fin 4) : ℝ :=
  deriv (slice f p axis) (p axis)

def HasCoordDeriv (f : Point → ℝ) (p : Point) (axis : Fin 4) (v : ℝ) : Prop :=
  HasDerivAt (slice f p axis) v (p axis)

@[simp]
theorem slice_center (f : Point → ℝ) (p : Point) (axis : Fin 4) :
    slice f p axis (p axis) = f p := by simp [slice]

theorem coordDeriv_eq {f : Point → ℝ} {p : Point} {axis : Fin 4} {v : ℝ}
    (h : HasCoordDeriv f p axis v) : coordDeriv f p axis = v := h.deriv

theorem hasCoordDeriv_const (c : ℝ) (p : Point) (axis : Fin 4) :
    HasCoordDeriv (fun _ => c) p axis 0 := hasDerivAt_const _ _

theorem hasCoordDeriv_neg {f : Point → ℝ} {p : Point} {axis : Fin 4} {v : ℝ}
    (h : HasCoordDeriv f p axis v) :
    HasCoordDeriv (fun q => -f q) p axis (-v) := h.neg

theorem hasCoordDeriv_mul {f g : Point → ℝ} {p : Point} {axis : Fin 4} {v z : ℝ}
    (hf : HasCoordDeriv f p axis v) (hg : HasCoordDeriv g p axis z) :
    HasCoordDeriv (fun q => f q * g q) p axis (v * g p + f p * z) := by
  simpa only [slice_center] using hf.mul hg

theorem hasCoordDeriv_exp_neg {U : Point → ℝ} {p : Point} {axis : Fin 4} {v : ℝ}
    (h : HasCoordDeriv U p axis v) :
    HasCoordDeriv (fun q => Real.exp (-U q)) p axis (-v * Real.exp (-U p)) := by
  simpa only [slice_center, mul_comm] using h.neg.exp

def amplitude (U P : Point → ℝ) (p : Point) : ℝ := P p * Real.exp (-U p)

theorem hasCoordDeriv_amplitude {U P : Point → ℝ} {p : Point} {axis : Fin 4}
    {u z : ℝ} (hU : HasCoordDeriv U p axis u) (hP : HasCoordDeriv P p axis z) :
    HasCoordDeriv (amplitude U P) p axis ((z - P p * u) * Real.exp (-U p)) := by
  convert hasCoordDeriv_mul hP (hasCoordDeriv_exp_neg hU) using 1
  dsimp [amplitude]
  ring


open KWStaticKWAlgebra

def reconstructedA (g : Fin 3 → Point → ℝ) (p : Point) : Fields :=
  staticA (fun j => g j p)

def reconstructedPhi (U Pr Pi : Point → ℝ) (g : Fin 3 → Point → ℝ)
    (p : Point) : Fields :=
  staticPhi (Real.exp (-U p)) (Pr p) (Pi p) (fun j => g j p)

def actualDA (g : Fin 3 → Point → ℝ) (p : Point) : Jets :=
  fun axis i k => coordDeriv (fun q => reconstructedA g q i k) p axis

def actualDPhi (U Pr Pi : Point → ℝ) (g : Fin 3 → Point → ℝ) (p : Point) : Jets :=
  fun axis i k => coordDeriv (fun q => reconstructedPhi U Pr Pi g q i k) p axis

theorem hasCoordDeriv_A (g : Fin 3 → Point → ℝ) (p : Point) (axis : Fin 4)
    (dg : Vec) (hg : ∀ j, HasCoordDeriv (g j) p axis (dg j)) (i : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q => reconstructedA g q i k) p axis (staticA dg i k) := by
  fin_cases i <;> fin_cases k <;> simp [reconstructedA, staticA] <;>
    first | exact hg _ | exact hasCoordDeriv_neg (hg _) | exact hasCoordDeriv_const _ _ _

theorem hasCoordDeriv_Phi (U Pr Pi : Point → ℝ) (g : Fin 3 → Point → ℝ)
    (p : Point) (axis : Fin 4) (u pr pi : ℝ) (dg : Vec)
    (hU : HasCoordDeriv U p axis u) (hPr : HasCoordDeriv Pr p axis pr)
    (hPi : HasCoordDeriv Pi p axis pi)
    (hg : ∀ j, HasCoordDeriv (g j) p axis (dg j)) (i : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q => reconstructedPhi U Pr Pi g q i k) p axis
      (staticPhi (Real.exp (-U p)) (pr-Pr p*u) (pi-Pi p*u) dg i k) := by
  have hr : HasCoordDeriv (fun q => Real.exp (-U q) * Pr q) p axis
      (Real.exp (-U p) * (pr-Pr p*u)) := by
    simpa only [amplitude, mul_comm] using hasCoordDeriv_amplitude hU hPr
  have hi : HasCoordDeriv (fun q => Real.exp (-U q) * Pi q) p axis
      (Real.exp (-U p) * (pi-Pi p*u)) := by
    simpa only [amplitude, mul_comm] using hasCoordDeriv_amplitude hU hPi
  fin_cases i <;> fin_cases k <;> simp [reconstructedPhi, staticPhi] <;>
    first | exact hg _ | exact hr | exact hi | simpa only [neg_mul] using hasCoordDeriv_neg hi
          | exact hasCoordDeriv_const _ _ _


/-- Insert a zero time derivative before the three spatial derivatives. -/
def timeSpatial (v : Vec) : Fin 4 → ℝ := ![0,v 0,v 1,v 2]

/-- Scalar and polynomial witnesses for the actual static reconstruction.
No symmetry of J, Cauchy-Riemann equation, or scalar PDE is included here. -/
structure StaticJet (U Pr Pi : Point → ℝ) (g : Fin 3 → Point → ℝ)
    (p : Point) (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ) : Prop where
  scalar : ∀ axis, HasCoordDeriv U p axis (timeSpatial (fun j => g j p) axis)
  gradient : ∀ axis j, HasCoordDeriv (g j) p axis (timeSpatial (J j) axis)
  polynomialReal : ∀ axis, HasCoordDeriv Pr p axis (timeSpatial ![pxr,pwr,0] axis)
  polynomialImag : ∀ axis, HasCoordDeriv Pi p axis (timeSpatial ![pxi,pwi,0] axis)

theorem actualDA_eq (U Pr Pi : Point → ℝ) (g : Fin 3 → Point → ℝ)
    (p : Point) (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi g p J pxr pxi pwr pwi) :
    actualDA g p = staticDA J := by
  ext axis i k
  change coordDeriv (fun q => reconstructedA g q i k) p axis = _
  rw [coordDeriv_eq (hasCoordDeriv_A g p axis (fun j => timeSpatial (J j) axis)
    (hj.gradient axis) i k)]
  fin_cases axis <;> fin_cases i <;> fin_cases k <;>
    simp [timeSpatial, staticA, staticDA, spatialDA]

theorem actualDPhi_eq (U Pr Pi : Point → ℝ) (g : Fin 3 → Point → ℝ)
    (p : Point) (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi g p J pxr pxi pwr pwi) :
    actualDPhi U Pr Pi g p =
      staticDPhi (Real.exp (-U p)) (Pr p) (Pi p) (fun j => g j p)
        J pxr pxi pwr pwi := by
  ext axis i k
  change coordDeriv (fun q => reconstructedPhi U Pr Pi g q i k) p axis = _
  rw [coordDeriv_eq (hasCoordDeriv_Phi U Pr Pi g p axis
    (timeSpatial (fun j => g j p) axis) (timeSpatial ![pxr,pwr,0] axis)
    (timeSpatial ![pxi,pwi,0] axis) (fun j => timeSpatial (J j) axis)
    (hj.scalar axis) (hj.polynomialReal axis) (hj.polynomialImag axis)
    (hj.gradient axis) i k)]
  fin_cases axis <;> fin_cases i <;> fin_cases k <;>
    simp [timeSpatial, staticPhi, staticDPhi, spatialDPhi]

theorem scalar_coordDeriv (U Pr Pi : Point → ℝ) (g : Fin 3 → Point → ℝ)
    (p : Point) (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi g p J pxr pxi pwr pwi) (j : Fin 3) :
    coordDeriv U p j.succ = g j p := by
  rw [coordDeriv_eq (hj.scalar j.succ)]
  fin_cases j <;> simp [timeSpatial]

theorem gradient_coordDeriv (U Pr Pi : Point → ℝ) (g : Fin 3 → Point → ℝ)
    (p : Point) (J : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (hj : StaticJet U Pr Pi g p J pxr pxi pwr pwi) (j b : Fin 3) :
    coordDeriv (g j) p b.succ = J j b := by
  rw [coordDeriv_eq (hj.gradient b.succ j)]
  fin_cases b <;> simp [timeSpatial]

end KWStaticKWDerivatives

#print axioms KWStaticKWDerivatives.hasCoordDeriv_Phi
#print axioms KWStaticKWDerivatives.actualDA_eq
#print axioms KWStaticKWDerivatives.actualDPhi_eq
#print axioms KWStaticKWDerivatives.scalar_coordDeriv
#print axioms KWStaticKWDerivatives.gradient_coordDeriv
