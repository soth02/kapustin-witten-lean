import FermiScalarJets
import FermiCurvatureDerivatives
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! Actual derivatives of the explicit Fermi connection expression.
The regularizer and its spatial derivatives are literal functions. ValidData
also ensures that the retained time derivative is a classical derivative,
not merely Lean's totalized derivative of an unspecified time profile.
No identification with a physical Cartesian source is asserted here. -/
noncomputable section
namespace KWTargetFermiConnectionJets
open KWTargetPerturbation (halfSpace)
open KWTargetApproximation KWMinimumTarget KWStaticKWAlgebra
open KWStaticKWDerivatives KWStaticKWReconstruction
open KWTargetFermiScalarJets KWTargetFermiCurvature
open KWTargetFermiCoreGeometry (curvature)
open KWTargetFermiResidual (fermiA fermiDA)
open scoped ContDiff

def regularizer (d : Data) (p : Point) : Vec :=
  (distanceProduct d p)⁻¹ • M1 d p

def regularizerDerivative (d : Data) (p : Point) : Fin 3 → Vec :=
  fun axis k => coordDeriv (fun q => regularizer d q k) p axis.succ

def connection (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Fields :=
  fermiA (coefficient d s j p) (regularizer d p) (fun i => gradient (U d) i p)

def connectionJets (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Jets :=
  fun axis i k => frameDerivative (factor d s j p) (fun q => connection d s j q i k) p axis

def timeDerivative (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : Vec :=
  fun k => frameDerivative (factor d s j p) (fun q => connection d s j q 0 k) p 0

/-- The actual regularizer is smooth at every positive-height point,
including directly above a root. No scalar or profile assumption is needed. -/
theorem regularizer_smooth_at (d : Data) (p : Point) (hp : p ∈ halfSpace) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (regularizer d) p := by
  have hy : 0 < p 3 := hp
  have hr (j : Fin 2) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (distance d j) p := by
    have hh : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun q : Point => (q 1-KWTargetApproximation.center d j)^2+(q 2)^2+(q 3)^2) :=
      ((((contDiff_apply ℝ ℝ 1).sub contDiff_const).pow 2).add
        ((contDiff_apply ℝ ℝ 2).pow 2)).add ((contDiff_apply ℝ ℝ 3).pow 2)
    exact hh.contDiffAt.sqrt (by positivity)
  have hD : ContDiffAt ℝ (∞ : WithTop ℕ∞) (distanceProduct d) p := (hr 0).mul (hr 1)
  have hn : distanceProduct d p ≠ 0 := by
    unfold distanceProduct distance
    positivity
  have hM : ContDiff ℝ (∞ : WithTop ℕ∞) (M1 d) := by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact contDiff_const
    · simp [M1,Pr,roots,KWScalarCoordinateBridge.polyRe,KWComplexRootPotential.polynomial,
        KWComplexRootPotential.factor]
      exact (((contDiff_apply ℝ ℝ 1).sub contDiff_const).mul
        ((contDiff_apply ℝ ℝ 1).add contDiff_const)).sub
        ((contDiff_apply ℝ ℝ 2).mul (contDiff_apply ℝ ℝ 2))
    · simp [M1,Pi,roots,KWScalarCoordinateBridge.polyIm,KWComplexRootPotential.polynomial,
        KWComplexRootPotential.factor]
      exact (((contDiff_apply ℝ ℝ 1).sub contDiff_const).mul (contDiff_apply ℝ ℝ 2)).add
        ((contDiff_apply ℝ ℝ 2).mul ((contDiff_apply ℝ ℝ 1).add contDiff_const))
  exact (hD.inv hn).smul hM.contDiffAt

/-- The actual curvature ratio is smooth wherever its denominator is nonzero. -/
theorem coefficient_smooth_at (d : Data) (hd : ValidData d)
    (s : Amplitude) (j : Fin 2) (p : Point)
    (hn : 1-curvature d s j (p 0)*p 2 ≠ 0) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (coefficient d s j) p := by
  have hf := (hd.2.2.2.2.2.1 j).1
  have hf1 := (contDiff_infty_iff_deriv.mp hf).2
  have hf2 := (contDiff_infty_iff_deriv.mp hf1).2
  have hu : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : Point => s j * deriv (d.profile j) (q 0)) :=
    contDiff_const.mul (hf1.comp (contDiff_apply ℝ ℝ 0))
  have hu' : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : Point => s j * deriv (deriv (d.profile j)) (q 0)) :=
    contDiff_const.mul (hf2.comp (contDiff_apply ℝ ℝ 0))
  have ha : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Point => alpha d s j (q 0)) :=
    (contDiff_const.add (hu.pow 2)).sqrt (fun q => by positivity)
  have hk : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Point => curvature d s j (q 0)) :=
    hu'.div (ha.pow 3) (fun q => by unfold alpha; positivity)
  exact hk.contDiffAt.div
    (contDiffAt_const.sub (hk.contDiffAt.mul ((contDiff_apply ℝ ℝ 2).contDiffAt))) hn

private theorem has_coord_self {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (axis : Fin 4) :
    HasCoordDeriv f p axis (coordDeriv f p axis) := by
  have hfu : DifferentiableAt ℝ f (Function.update p axis (p axis)) := by simpa using hf
  have hh := hfu.comp (p axis) (hasDerivAt_update p axis (p axis)).differentiableAt
  exact hh.hasDerivAt

private theorem canonicalize {f : Point → ℝ} {p : Point} {axis : Fin 4} {v : ℝ}
    (h : HasCoordDeriv f p axis v) : HasCoordDeriv f p axis (coordDeriv f p axis) := by
  rw [coordDeriv_eq h]
  exact h

/-- Every coordinate derivative exists classically, and the actual scaled
directional jets equal the finite `fermiDA` array. The time entry is retained
as its actual value, while the spatial curvature derivatives and all product
rules are derived. No scalar PDE or source-covariance theorem is used. -/
theorem connection_jets (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (j : Fin 2) (p : Point) (hp : p ∈ halfSpace)
    (hn : 1-curvature d s j (p 0)*p 2 ≠ 0) :
    (∀ axis i k, HasCoordDeriv (fun q => connection d s j q i k) p axis
      (coordDeriv (fun q => connection d s j q i k) p axis)) ∧
    connectionJets d s j p = fermiDA (coefficient d s j p) (regularizer d p)
      (regularizerDerivative d p) (timeDerivative d s j p)
      (KWJointC2Reconstruction.hessian d.scalar p) := by
  have hj := canonical_static_jet d hs p hp
  have hc (axis : Fin 4) := has_coord_self
    ((coefficient_smooth_at d hd s j p hn).differentiableAt (by norm_num)) axis
  have hJ (axis : Fin 4) (k : Fin 3) :
      HasCoordDeriv (fun q => regularizer d q k) p axis
        (coordDeriv (fun q => regularizer d q k) p axis) := by
    have hreg := (regularizer_smooth_at d p hp).differentiableAt (by norm_num)
    exact has_coord_self ((differentiableAt_apply k (regularizer d p)).comp p hreg) axis
  have hA0 (axis : Fin 4) (k : Fin 3) :
      HasCoordDeriv (fun q => connection d s j q 0 k) p axis
        (-coordDeriv (coefficient d s j) p axis * regularizer d p k +
          -coefficient d s j p * coordDeriv (fun q => regularizer d q k) p axis) := by
    simpa [connection,fermiA,Pi.smul_apply] using hasCoordDeriv_mul
      (hasCoordDeriv_neg (hc axis)) (hJ axis k)
  have hA1 (axis : Fin 4) : HasCoordDeriv (fun q => connection d s j q 1 0) p axis
      (timeSpatial (KWJointC2Reconstruction.hessian d.scalar p 1) axis) := hj.gradient axis 1
  have hA2 (axis : Fin 4) : HasCoordDeriv (fun q => connection d s j q 2 0) p axis
      (-timeSpatial (KWJointC2Reconstruction.hessian d.scalar p 0) axis) :=
    hasCoordDeriv_neg (hj.gradient axis 0)
  have hraw (axis i k) : coordDeriv (fun q => connection d s j q i k) p axis =
      (![(-coordDeriv (coefficient d s j) p axis) • regularizer d p +
          (-coefficient d s j p) • (fun l => coordDeriv (fun q => regularizer d q l) p axis),
        ![timeSpatial (KWJointC2Reconstruction.hessian d.scalar p 1) axis,0,0],
        ![-timeSpatial (KWJointC2Reconstruction.hessian d.scalar p 0) axis,0,0],0] : Fields) i k := by
    fin_cases i
    · exact coordDeriv_eq (hA0 axis k)
    · fin_cases k
      · exact coordDeriv_eq (hA1 axis)
      · exact coordDeriv_eq (hasCoordDeriv_const 0 p axis)
      · exact coordDeriv_eq (hasCoordDeriv_const 0 p axis)
    · fin_cases k
      · exact coordDeriv_eq (hA2 axis)
      · exact coordDeriv_eq (hasCoordDeriv_const 0 p axis)
      · exact coordDeriv_eq (hasCoordDeriv_const 0 p axis)
    · exact coordDeriv_eq (hasCoordDeriv_const 0 p axis)
  constructor
  · intro axis i k
    fin_cases i <;> fin_cases k
    all_goals first | exact canonicalize (hA0 axis _) | exact canonicalize (hA1 axis) |
      exact canonicalize (hA2 axis) | exact canonicalize (hasCoordDeriv_const 0 p axis)
  · obtain ⟨hcx,hcw,hcy⟩ := coefficient_spatial_derivatives d s j p hn
    ext axis i k
    fin_cases axis <;> fin_cases i <;> fin_cases k <;>
      simp [connectionJets,frameDerivative,fermiDA,timeDerivative,hraw,
        hcx,hcw,hcy,regularizerDerivative,timeSpatial,Pi.smul_apply,Pi.add_apply]

end KWTargetFermiConnectionJets
