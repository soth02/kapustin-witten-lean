import A3GaugeRotation
import A3RotationSmooth


/-! Actual first differentiation of a changing rotation and vector. No
Maurer-Cartan equation or second derivative is inferred in this module. -/
noncomputable section
namespace KWA3GaugeDifferential
open KWStaticKWAlgebra KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA4FrameExtraction KWA4NahmRotation KWA3GaugeRotation KWA3RotationSmooth
open Filter Set
open scoped Topology
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

theorem matrix_action_curve (U : ℝ → Rot) (v : ℝ → Vec) (D : Rot) (dv : Vec) (t : ℝ)
    (hU : HasDerivAt U D t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun x => (U x).mulVec (v x))
      (D.mulVec (v t)+(U t).mulVec dv) t := by
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun x => ∑ j : Fin 3,U x i j*v x j)
    ((∑ j : Fin 3,D i j*v t j)+(∑j : Fin 3,U t i j*dv j)) t
  rw [←Finset.sum_add_distrib]
  apply HasDerivAt.sum
  intro j _
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hU i) j)).mul (hasDerivAt_pi.mp hv j)

theorem transpose_curve (U : ℝ → Rot) (D : Rot) (t : ℝ) (hU : HasDerivAt U D t) :
    HasDerivAt (fun x => (U x).transpose) D.transpose t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hU j) i

/-- Differentiating the actual local orthogonality identity determines the
inverse derivative from the forward derivative. No inverse derivative is supplied. -/
theorem inverse_derivative (U : ℝ → Rot) (D : Rot) (t : ℝ) (B w : Vec)
    (hU : HasDerivAt U D t) (horth : ∀ᶠx in 𝓝 t,(U x).transpose*U x=1)
    (hD : ∀z : Vec,D.mulVec z= -KWStaticKWAlgebra.bracket B ((U t).mulVec z)) :
    D.transpose.mulVec w = (U t).transpose.mulVec (KWStaticKWAlgebra.bracket B w) := by
  have ho := horth.self_of_nhds
  have hr : U t*(U t).transpose=1 := Matrix.mul_eq_one_comm.mp ho
  let z : Vec := (U t).transpose.mulVec w
  have hv := matrix_action_curve U (fun _ => z) D 0 t hU (hasDerivAt_const _ _)
  have hround := matrix_action_curve (fun x => (U x).transpose)
    (fun x => (U x).mulVec z) D.transpose _ t (transpose_curve U D t hU) hv
  have he : (fun x => (U x).transpose.mulVec ((U x).mulVec z)) =ᶠ[𝓝 t] (fun _ => z) := by
    filter_upwards [horth] with x hx
    rw [Matrix.mulVec_mulVec,hx,Matrix.one_mulVec]
  have hz := hround.unique ((hasDerivAt_const t z).congr_of_eventuallyEq he)
  simp only [Matrix.mulVec_zero,add_zero,z,Matrix.mulVec_mulVec,hr,Matrix.one_mulVec,hD,
    Matrix.mulVec_neg] at hz
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hz)

/-- Actual product rule for the inverse homogeneous action, in the positive
right-logarithmic convention used by homogeneousJets. -/
theorem inverse_action_curve (U : ℝ → Rot) (v : ℝ → Vec) (D : Rot) (dv B : Vec) (t : ℝ)
    (hU : HasDerivAt U D t) (hv : HasDerivAt v dv t)
    (horth : ∀ᶠx in 𝓝 t,(U x).transpose*U x=1)
    (hD : ∀z : Vec,D.mulVec z= -KWStaticKWAlgebra.bracket B ((U t).mulVec z))
    (hb : ∀x y,KWStaticKWAlgebra.bracket ((U t).transpose.mulVec x) ((U t).transpose.mulVec y)=
      (U t).transpose.mulVec (KWStaticKWAlgebra.bracket x y)) :
    HasDerivAt (fun x => (U x).transpose.mulVec (v x))
      ((U t).transpose.mulVec dv+
        KWStaticKWAlgebra.bracket ((U t).transpose.mulVec B) ((U t).transpose.mulVec (v t))) t := by
  have h := matrix_action_curve (fun x => (U x).transpose) v D.transpose dv t
    (transpose_curve U D t hU) hv
  rw [inverse_derivative U D t B (v t) hU horth hD,←hb,add_comm] at h
  exact h

end KWA3GaugeDifferential

