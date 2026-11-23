import FermiResidualProfile
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! Actual ordinary phase and regularizer derivatives in the first three
Fermi profile rows. Every derivative is obtained from the fixed polynomial,
the positive spatial radii, and actual product/quotient rules. No scalar
regularity estimate, derivative array, or residual bound is assumed. -/
noncomputable section
namespace KWTargetFermiProfileTangential
open KWTargetPerturbation (Point halfSpace)
open KWTargetApproximation KWTargetBoundary
open KWStaticKWAlgebra
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice coordDeriv_eq hasCoordDeriv_mul)
open KWStaticKWReconstruction (gradient)
open KWTargetFermiConnectionJets KWTargetFermiResidualProfile
open KWTargetScalarResidualInput KWTargetOrdinaryTrace
open scoped ContDiff

private def realRate (p : Point) : Fin 4 → ℝ := ![0,2*p 1,-2*p 2,0]
private def imagRate (p : Point) : Fin 4 → ℝ := ![0,2*p 2,2*p 1,0]

def phaseRate (d : Data) (p : Point) : Fin 4 → ℝ :=
  ![0,-referenceTangential d (boundaryPoint p) 1,
    referenceTangential d (boundaryPoint p) 0,0]

private theorem polynomial_values (d : Data) (p : Point) :
    Pr d p=(p 1)^2-(p 2)^2-d.a^2 ∧ Pi d p=2*p 1*p 2 := by
  constructor <;>
    simp [Pr,Pi,roots,KWScalarCoordinateBridge.polyRe,KWScalarCoordinateBridge.polyIm,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor] <;> ring

private theorem real_at_zero (d : Data) (p : Point) :
    Pr d (extendPoint (boundaryPoint p) 0)=Pr d p := rfl

private theorem imag_at_zero (d : Data) (p : Point) :
    Pi d (extendPoint (boundaryPoint p) 0)=Pi d p := rfl

private theorem polynomial_jets (d : Data) (p : Point) (axis : Fin 4) :
    HasCoordDeriv (Pr d) p axis (realRate p axis) ∧
    HasCoordDeriv (Pi d) p axis (imagRate p axis) := by
  have hr := KWScalarCoordinateBridge.hasCoordDeriv_polyRe (roots d) p axis
  have hi := KWScalarCoordinateBridge.hasCoordDeriv_polyIm (roots d) p axis
  constructor
  · fin_cases axis <;> simpa [Pr,realRate,roots,KWComplexRootPotential.slope,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,two_mul] using hr
  · fin_cases axis <;> simpa [Pi,imagRate,roots,KWComplexRootPotential.slope,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,two_mul] using hi

private theorem polynomial_smooth (d : Data) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (Pr d) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞) (Pi d) := by
  have hr : Pr d=(fun p : Point => (p 1)^2-(p 2)^2-d.a^2) :=
    funext (fun p => (polynomial_values d p).1)
  have hi : Pi d=(fun p : Point => 2*p 1*p 2) :=
    funext (fun p => (polynomial_values d p).2)
  rw [hr,hi]
  constructor
  · exact (((contDiff_apply ℝ ℝ 1).pow 2).sub ((contDiff_apply ℝ ℝ 2).pow 2)).sub contDiff_const
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 1)).mul (contDiff_apply ℝ ℝ 2)

private theorem modulus_square (d : Data) (p : Point) :
    (boundaryModulus d (boundaryPoint p))^2=(Pr d p)^2+(Pi d p)^2 :=
  Real.sq_sqrt (by positivity)

private theorem distance_smooth (d : Data) (p : Point) (hp : p∈halfSpace) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (distanceProduct d) p := by
  have hy : 0<p 3 := hp
  have hr (j : Fin 2) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (distance d j) p := by
    have hh : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun q : Point => (q 1-center d j)^2+(q 2)^2+(q 3)^2) :=
      ((((contDiff_apply ℝ ℝ 1).sub contDiff_const).pow 2).add
        ((contDiff_apply ℝ ℝ 2).pow 2)).add ((contDiff_apply ℝ ℝ 3).pow 2)
    exact hh.contDiffAt.sqrt (by positivity)
  exact (hr 0).mul (hr 1)

/-- The actual amplitude ratio is jointly smooth on the positive ordinary
region. This supplies differentiability before its canonical derivative is used. -/
theorem ratio_smooth_at (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (modulusRatio d) p := by
  have hy : 0<p 3 := hp
  have hB : 0<boundaryModulus d (boundaryPoint p) := ho
  have hs := modulus_square d p
  have hpoly := polynomial_smooth d
  have hb : ContDiffAt ℝ (∞ : WithTop ℕ∞)
      (fun q : Point => boundaryModulus d (boundaryPoint q)) p :=
    (((hpoly.1.pow 2).add (hpoly.2.pow 2)).contDiffAt).sqrt (by nlinarith)
  have hD : distanceProduct d p≠0 := by unfold distanceProduct distance; positivity
  exact hb.div (distance_smooth d p hp) hD

private theorem phase_rate_identity (d : Data) (p : Point) (axis : Fin 4) :
    phaseRate d p axis=
      (Pr d p*imagRate p axis-Pi d p*realRate p axis)/
        ((Pr d p)^2+(Pi d p)^2) := by
  obtain ⟨hr,hi⟩ := polynomial_values d p
  rw [hr,hi]
  fin_cases axis <;> simp [phaseRate,realRate,imagRate,referenceTangential,boundaryPoint]
  all_goals ring

private theorem modulus_jet (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) :
    HasCoordDeriv (fun q => boundaryModulus d (boundaryPoint q)) p axis
      ((Pr d p*realRate p axis+Pi d p*imagRate p axis)/boundaryModulus d (boundaryPoint p)) := by
  obtain ⟨hr,hi⟩ := polynomial_jets d p axis
  have hs := modulus_square d p
  have hB : 0<boundaryModulus d (boundaryPoint p) := ho
  have hh := ((hr.pow 2).add (hi.pow 2)).sqrt (by simp only [KWStaticKWDerivatives.slice_center]; nlinarith)
  unfold HasCoordDeriv
  convert hh using 1
  simp only [KWStaticKWDerivatives.slice_center]
  change _=(2*(Pr d p)^(2-1)*realRate p axis+2*(Pi d p)^(2-1)*imagRate p axis)/
    (2*boundaryModulus d (boundaryPoint p))
  ring

/-- Actual phase derivatives, including the Cauchy--Riemann signs. This
needs polynomial nonvanishing, but neither positive height nor scalar data. -/
theorem phase_has_coord_derivatives (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q => boundaryT1 d (boundaryPoint q) k) p axis
      (phaseRate d p axis*boundaryT2 d (boundaryPoint p) k) := by
  obtain ⟨hr,hi⟩ := polynomial_jets d p axis
  have hb := modulus_jet d p ho axis
  have hn : boundaryModulus d (boundaryPoint p)≠0 := ne_of_gt ho
  have hs := modulus_square d p
  have hbs : (slice (fun q => boundaryModulus d (boundaryPoint q)) p axis) (p axis)≠0 := by
    simpa using hn
  rw [phase_rate_identity,←hs]
  unfold HasCoordDeriv
  fin_cases k
  · simpa [slice,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply] using
      (hasDerivAt_const (p axis) (0:ℝ))
  · have hh := hr.div hb hbs
    convert hh using 1
    · ext t
      simp [slice,boundaryT1,M1,Pi.smul_apply,div_eq_mul_inv,mul_comm,real_at_zero]
    · simp only [KWStaticKWDerivatives.slice_center]
      change _=(realRate p axis*boundaryModulus d (boundaryPoint p)-Pr d p*
        ((Pr d p*realRate p axis+Pi d p*imagRate p axis)/boundaryModulus d (boundaryPoint p)))/
          (boundaryModulus d (boundaryPoint p))^2
      simp only [boundaryT2,M2,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_one,imag_at_zero]
      field_simp [hn]
      linear_combination -(realRate p axis)*(boundaryModulus d (boundaryPoint p))^3*hs
  · have hh := hi.div hb hbs
    convert hh using 1
    · ext t
      simp [slice,boundaryT1,M1,Pi.smul_apply,div_eq_mul_inv,mul_comm,imag_at_zero]
    · simp only [KWStaticKWDerivatives.slice_center]
      change _=(imagRate p axis*boundaryModulus d (boundaryPoint p)-Pi d p*
        ((Pr d p*realRate p axis+Pi d p*imagRate p axis)/boundaryModulus d (boundaryPoint p)))/
          (boundaryModulus d (boundaryPoint p))^2
      simp only [boundaryT2,M2,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_two,real_at_zero]
      field_simp [hn]
      linear_combination -(imagRate p axis)*(boundaryModulus d (boundaryPoint p))^3*hs

private theorem regularizer_as_phase (d : Data) (p : Point) :
    regularizer d p=modulusRatio d p • boundaryT1 d (boundaryPoint p) := by
  have hs := modulus_square d p
  by_cases hB : boundaryModulus d (boundaryPoint p)=0
  · have hr : Pr d p=0 := by rw [hB] at hs; nlinarith [sq_nonneg (Pi d p)]
    have hi : Pi d p=0 := by rw [hB] at hs; nlinarith [sq_nonneg (Pr d p)]
    simp [regularizer,modulusRatio,hB,M1,hr,hi]
  · ext k
    have hM : M1 d (extendPoint (boundaryPoint p) 0) k=M1 d p k := rfl
    simp only [regularizer,modulusRatio,boundaryT1,Pi.smul_apply,smul_eq_mul,hM]
    simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,hB]

private theorem ratio_coordinate_witness (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) :
    HasCoordDeriv (modulusRatio d) p axis (coordDeriv (modulusRatio d) p axis) := by
  have hd := (ratio_smooth_at d p hp ho).differentiableAt (by norm_num)
  have hd' : DifferentiableAt ℝ (modulusRatio d) (Function.update p axis (p axis)) := by simpa using hd
  exact (hd'.comp (p axis) (hasDerivAt_update p axis (p axis)).differentiableAt).hasDerivAt

private theorem regularizer_jets (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 3) (k : Fin 3) :
    regularizerDerivative d p axis k=
      coordDeriv (modulusRatio d) p axis.succ*boundaryT1 d (boundaryPoint p) k+
      modulusRatio d p*phaseRate d p axis.succ*boundaryT2 d (boundaryPoint p) k := by
  have hh := hasCoordDeriv_mul (ratio_coordinate_witness d p hp ho axis.succ)
    (phase_has_coord_derivatives d p ho axis.succ k)
  have he : (fun q => regularizer d q k)=
      (fun q => modulusRatio d q*boundaryT1 d (boundaryPoint q) k) := by
    funext q
    exact congrFun (regularizer_as_phase d q) k
  unfold regularizerDerivative
  rw [he,coordDeriv_eq hh]
  ring

private theorem regularizer_bracket (d : Data) (p : Point) :
    bracket (regularizer d p) KWTargetFermiResidual.T=
      (-modulusRatio d p) • boundaryT2 d (boundaryPoint p) := by
  rw [regularizer_as_phase]
  ext k
  fin_cases k <;> simp [bracket,KWTargetFermiResidual.T,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply]

/-- All three remaining nonzero spatial rows in terms of actual ratio
derivatives and actual scalar gradient errors. No reference-gradient pole
survives; the polynomial phase identities are proved above. -/
theorem tangential_rows (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    profile d p 0=coordDeriv (modulusRatio d) p 1 • boundaryT1 d (boundaryPoint p)+
      (modulusRatio d p*gradientError d p 1) • boundaryT2 d (boundaryPoint p) ∧
    profile d p 1=coordDeriv (modulusRatio d) p 2 • boundaryT1 d (boundaryPoint p)-
      (modulusRatio d p*gradientError d p 0) • boundaryT2 d (boundaryPoint p) ∧
    profile d p 2=coordDeriv (modulusRatio d) p 3 • boundaryT1 d (boundaryPoint p) := by
  have hj := regularizer_jets d p hp ho
  have hb := regularizer_bracket d p
  constructor
  · ext k
    change regularizerDerivative d p 0 k-gradient (U d) 1 p*
      bracket (regularizer d p) KWTargetFermiResidual.T k=_
    rw [hj,hb]
    simp [phaseRate,gradientError,Pi.smul_apply,Pi.add_apply]
    ring
  constructor
  · ext k
    change regularizerDerivative d p 1 k+gradient (U d) 0 p*
      bracket (regularizer d p) KWTargetFermiResidual.T k=_
    rw [hj,hb]
    simp [phaseRate,gradientError,Pi.smul_apply,Pi.sub_apply]
    ring
  · ext k
    change regularizerDerivative d p 2 k=_
    rw [hj]
    simp [phaseRate,Pi.smul_apply]

/-- The actual normal derivative of B/(R0 R1), including directly above a
root. The numerator is constant in height; both spatial radii are positive.
No scalar or polynomial-nonvanishing hypothesis is needed for this derivative. -/
theorem ratio_has_y_derivative (d : Data) (p : Point) (hp : p∈halfSpace) :
    HasCoordDeriv (modulusRatio d) p 3
      (-modulusRatio d p*p 3*((distance d 0 p)^(-2 : ℤ)+(distance d 1 p)^(-2 : ℤ))) := by
  have hy : 0<p 3 := hp
  have hn (j : Fin 2) : distance d j p≠0 := by unfold distance; positivity
  have hd (j : Fin 2) : HasCoordDeriv (distance d j) p 3 (p 3/distance d j p) := by
    have hh := (((hasDerivAt_id (p 3)).pow 2).const_add
      ((p 1-center d j)^2+(p 2)^2)).sqrt
        (by positivity : (p 1-center d j)^2+(p 2)^2+(p 3)^2≠0)
    change HasDerivAt (fun y : ℝ => Real.sqrt ((p 1-center d j)^2+(p 2)^2+y^2))
      (p 3/distance d j p) (p 3)
    convert hh using 1
    dsimp [distance]
    ring
  have hD := hasCoordDeriv_mul (hd 0) (hd 1)
  have hb : HasCoordDeriv (fun q => boundaryModulus d (boundaryPoint q)) p 3 0 := by
    change HasDerivAt (fun _ : ℝ => boundaryModulus d (boundaryPoint p)) 0 (p 3)
    exact hasDerivAt_const _ _
  have hDn : slice (fun q => distance d 0 q*distance d 1 q) p 3 (p 3)≠0 := by
    simpa using mul_ne_zero (hn 0) (hn 1)
  have hh := hb.div hD hDn
  unfold HasCoordDeriv
  convert hh using 1
  simp only [KWStaticKWDerivatives.slice_center]
  unfold modulusRatio distanceProduct
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hn 0,hn 1]
  ring

end KWTargetFermiProfileTangential
