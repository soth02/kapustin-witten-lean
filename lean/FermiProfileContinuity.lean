import FermiResidualProfile
import FermiCoefficientRegularity

/-! Joint regularity of the actual fixed residual profile on the open
positive half-space. Canonical derivatives of the regularizer are identified
locally with its actual Frechet derivative before their continuity is used.
No PDE, boundary estimate, or assigned derivative continuity is assumed. -/
noncomputable section
namespace KWTargetFermiProfileContinuity
open KWTargetPerturbation (Point halfSpace)
open KWTargetApproximation KWMinimumTarget KWStaticKWAlgebra
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv coordDeriv_eq)
open KWStaticKWReconstruction (gradient)
open KWTargetFermiConnectionJets KWTargetFermiResidualProfile
open KWTargetFermiCoefficientRegularity
open Set Filter
open scoped Topology ContDiff

private theorem coordinate_fderiv {f : Point → ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (axis : Fin 4) :
    coordDeriv f p axis=fderiv ℝ f p (Pi.single axis 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) (Function.update p axis (p axis)) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p axis) (hasDerivAt_update p axis (p axis))).deriv

private theorem regularizer_derivative_c1 (d : Data) (p : Point) (hp : p∈halfSpace)
    (i : Fin 3) : ContDiffAt ℝ 1 (fun q => regularizerDerivative d q i) p := by
  apply contDiffAt_pi.mpr
  intro k
  have hs : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun q => regularizer d q k) p :=
    contDiffAt_pi.mp (regularizer_smooth_at d p hp) k
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (fun q => regularizer d q k)) p :=
    hs.fderiv_right (by norm_num; exact WithTop.coe_le_coe.mpr le_top)
  have he : ContDiffAt ℝ 1
      (fun q => fderiv ℝ (fun z => regularizer d z k) q (Pi.single i.succ 1)) p :=
    hd.clm_apply contDiffAt_const
  apply he.congr_of_eventuallyEq
  have hopen : IsOpen (halfSpace : Set Point) := isOpen_lt continuous_const (continuous_apply 3)
  filter_upwards [hopen.mem_nhds hp] with q hq
  have hqreg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun z => regularizer d z k) q :=
    contDiffAt_pi.mp (regularizer_smooth_at d q hq) k
  exact coordinate_fderiv (hqreg.differentiableAt (by norm_num)) i.succ

private theorem bracket_c1 {F G : Point → Vec} {p : Point}
    (hF : ContDiffAt ℝ 1 F p) (hG : ContDiffAt ℝ 1 G p) :
    ContDiffAt ℝ 1 (fun q => bracket (F q) (G q)) p := by
  have hf := contDiffAt_pi.mp hF
  have hg := contDiffAt_pi.mp hG
  apply contDiffAt_pi.mpr
  intro k
  fin_cases k
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  · exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

/-- The actual profile is jointly C1 at every positive-height point,
including directly above roots. Only smoothness of the supplied scalar is used. -/
theorem profile_c1_at (d : Data) (hs : ScalarSmooth d) (p : Point) (hp : p∈halfSpace) :
    ContDiffAt ℝ 1 (profile d) p := by
  have hJ : ContDiffAt ℝ 1 (regularizer d) p :=
    (regularizer_smooth_at d p hp).of_le (by norm_num)
  have hDJ := regularizer_derivative_c1 d p hp
  have hg := gradient_c1_at d hs p hp
  have hPhi2 : ContDiffAt ℝ 1 (fun q => (staticBackground d).2 q 2) p :=
    contDiffAt_pi.mp (staticHiggs_c1_at d hs p hp) 2
  have hJT := bracket_c1 hJ (contDiffAt_const :
    ContDiffAt ℝ 1 (fun _ : Point => KWTargetFermiResidual.T) p)
  have hJPhi := bracket_c1 hJ hPhi2
  have hgT := (hg 2).smul (contDiffAt_const :
    ContDiffAt ℝ 1 (fun _ : Point => KWTargetFermiResidual.T) p)
  have hJgT := bracket_c1 hJ hgT
  apply contDiffAt_pi.mpr
  intro row
  fin_cases row
  · exact (hDJ 0).sub ((hg 1).smul hJT)
  · exact (hDJ 1).add ((hg 0).smul hJT)
  · exact hDJ 2
  · exact contDiffAt_const
  · exact (hgT.sub hJPhi).neg
  · exact contDiffAt_const
  · exact hPhi2.add hJgT

/-- Continuity of the actual fixed profile, ready for compact-set bounds.
This is not a bound at y=0, at infinity, or across a singular boundary limit. -/
theorem profile_continuousOn (d : Data) (hs : ScalarSmooth d) :
    ContinuousOn (profile d) halfSpace := by
  intro p hp
  exact (profile_c1_at d hs p hp).continuousAt.continuousWithinAt

end KWTargetFermiProfileContinuity
