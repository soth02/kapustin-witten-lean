import FermiRealizedResidual
import ApproximationSource
import ScalarResidualInput

/-! The actual fixed-background Fermi residual profile and its ordinary
boundary pole cancellation. The profile has no bend or strand parameter.
All scalar gradients and regularizer derivatives remain canonical derivatives.
These are exact identities, not scalar estimates or source-norm bounds. -/
noncomputable section
namespace KWTargetFermiResidualProfile
open KWTargetPerturbation (Point halfSpace)
open KWTargetApproximation KWTargetBoundary KWTargetSource
open KWStaticKWAlgebra
open KWStaticKWReconstruction (gradient)
open KWTargetFermiConnectionJets KWTargetFermiCurvature
open KWTargetFermiRealizedResidual KWTargetScalarResidualInput KWTargetOrdinaryBound

/-- Actual fixed-background coefficients, in row order 01,02,03,12,13,23,G. -/
def profile (d : Data) (p : Point) : SourceValue :=
  let J := regularizer d p
  let dJ := regularizerDerivative d p
  let g := fun i => gradient (U d) i p
  let Phi := (staticBackground d).2 p
  ![dJ 0-(g 1) • bracket J KWTargetFermiResidual.T,
    dJ 1+(g 0) • bracket J KWTargetFermiResidual.T,
    dJ 2,0,-((g 2) • KWTargetFermiResidual.T-bracket J (Phi 2)),
    0,Phi 2+bracket J ((g 2) • KWTargetFermiResidual.T)]

/-- Every actual residual coefficient has the same curvature factor.
The identity is total, including zero curvature, without division by it. -/
theorem profile_factor (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    residualExpression d s j p=coefficient d s j p • profile d p := by
  ext row k
  fin_cases row <;> simp [residualExpression,profile,Pi.smul_apply]
  all_goals ring

def modulusRatio (d : Data) (p : Point) : ℝ :=
  boundaryModulus d (boundaryPoint p)/distanceProduct d p

def exponentialError (d : Data) (p : Point) : ℝ :=
  Real.exp (-ordinaryRemainder d (boundaryPoint p) (p 3))-1

/-- Rational regularizer discrepancy after the apparent 1/y is cancelled.
Its numerator visibly contains y; its denominator is positive at ordinary
boundary points and at every positive-height point. -/
def heightDiscrepancy (d : Data) (p : Point) : ℝ :=
  p 3*((planarDistance d 0 (boundaryPoint p))^2+
    (planarDistance d 1 (boundaryPoint p))^2+(p 3)^2)/
      (distanceProduct d p*(distanceProduct d p+boundaryModulus d (boundaryPoint p)))

private theorem distance_positive (d : Data) (p : Point) (hp : p∈halfSpace) :
    0<distanceProduct d p := by
  have hy : 0<p 3 := hp
  unfold distanceProduct distance
  positivity

private theorem full_distance_square (d : Data) (p : Point) (j : Fin 2) :
    (distance d j p)^2=(planarDistance d j (boundaryPoint p))^2+(p 3)^2 := by
  unfold distance planarDistance boundaryPoint
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  rfl

private theorem product_square_defect (d : Data) (p : Point) :
    (distanceProduct d p)^2-(boundaryModulus d (boundaryPoint p))^2=
      (p 3)^2*((planarDistance d 0 (boundaryPoint p))^2+
        (planarDistance d 1 (boundaryPoint p))^2+(p 3)^2) := by
  rw [distanceProduct,mul_pow,full_distance_square,full_distance_square,
    modulus_product,mul_pow]
  ring

/-- The regularizer's apparent boundary pole is an explicit rational term
with a factor of y. No polynomial nonvanishing is needed at positive height. -/
theorem regularizer_defect_identity (d : Data) (p : Point) (hp : p∈halfSpace) :
    (1-modulusRatio d p)/(p 3)=heightDiscrepancy d p := by
  have hy : p 3≠0 := ne_of_gt hp
  have hD := ne_of_gt (distance_positive d p hp)
  have hsum : distanceProduct d p+boundaryModulus d (boundaryPoint p)≠0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (distance_positive d p hp) (Real.sqrt_nonneg _))
  have hs := product_square_defect d p
  unfold modulusRatio heightDiscrepancy
  field_simp [hy,hD,hsum]
  linear_combination (distanceProduct d p)*hs

private theorem point_reconstruct (p : Point) : extendPoint (boundaryPoint p) (p 3)=p := by
  ext k
  fin_cases k <;> rfl

private theorem modulus_square (d : Data) (p : Point) :
    (boundaryModulus d (boundaryPoint p))^2=(Pr d p)^2+(Pi d p)^2 := by
  exact Real.sq_sqrt (by positivity)

private theorem exponential_relation (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    exponentialError d p+1=p 3*boundaryModulus d (boundaryPoint p)*Real.exp (-U d p) := by
  have hy : 0<p 3 := hp
  have hB : 0<boundaryModulus d (boundaryPoint p) := ho
  unfold exponentialError ordinaryRemainder
  rw [point_reconstruct,sub_add_cancel,neg_sub,Real.exp_sub,Real.exp_log (mul_pos hy hB)]
  simp [Real.exp_neg,div_eq_mul_inv]

private theorem rows_unreduced (d : Data) (p : Point) :
    profile d p 4=(Real.exp (-U d p)*((Pr d p)^2+(Pi d p)^2)/distanceProduct d p-
      gradient (U d) 2 p) • KWTargetFermiResidual.T ∧
    profile d p 6=(Real.exp (-U d p)-gradient (U d) 2 p/distanceProduct d p) • M2 d p := by
  constructor <;> ext k <;> fin_cases k <;>
    simp [profile,regularizer,staticBackground,KWStaticKWReconstruction.higgs,
      KWStaticKWDerivatives.reconstructedPhi,staticPhi,KWTargetFermiResidual.T,
      M1,M2,bracket,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,div_eq_mul_inv]
  all_goals ring

/-- Exact cancellation in the 13 and negative-codivergence rows. The only
remaining scalar quantities are the actual exponential error and canonical
normal-gradient error. This does not assume or prove their decay rates. -/
theorem ordinary_rows (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    profile d p 4=(modulusRatio d p*exponentialError d p/(p 3)-
      heightDiscrepancy d p-gradientError d p 2) • KWTargetFermiResidual.T ∧
    profile d p 6=(exponentialError d p/(p 3)+heightDiscrepancy d p-
      modulusRatio d p*gradientError d p 2) • boundaryT2 d (boundaryPoint p) := by
  have hy : p 3≠0 := ne_of_gt hp
  have hD := ne_of_gt (distance_positive d p hp)
  have hB : boundaryModulus d (boundaryPoint p)≠0 := ne_of_gt ho
  have he := exponential_relation d p hp ho
  have hexp : Real.exp (-U d p)=
      (exponentialError d p+1)/(p 3*boundaryModulus d (boundaryPoint p)) := by
    apply (eq_div_iff (mul_ne_zero hy hB)).mpr
    simpa [mul_comm,mul_left_comm,mul_assoc] using he.symm
  have hs := modulus_square d p
  obtain ⟨h4,h6⟩ := rows_unreduced d p
  rw [h4,h6,←regularizer_defect_identity d p hp]
  constructor
  · congr 1
    rw [←hs,hexp]
    unfold modulusRatio gradientError
    simp only [Matrix.cons_val_two]
    field_simp [hy,hD,hB]
    ring
  · ext k
    have hM : M2 d (extendPoint (boundaryPoint p) 0) k=M2 d p k := rfl
    simp only [boundaryT2,Pi.smul_apply,smul_eq_mul,hM]
    rw [hexp]
    unfold modulusRatio gradientError
    simp only [Matrix.cons_val_two]
    field_simp [hy,hD,hB]
    ring

end KWTargetFermiResidualProfile
