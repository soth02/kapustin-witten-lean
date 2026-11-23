import EnergyFunctionals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped ContDiff
namespace KWTargetApproximation
open KWTargetPerturbation

abbrev BoundaryPoint := Fin 3 → ℝ
abbrev Amplitude := Fin 2 → ℝ

structure Data where
  a : ℝ
  profile : Fin 2 → ℝ → ℝ
  planarCutoff : Fin 2 → (ℝ × ℝ) → ℝ
  r1 : ℝ
  r2 : ℝ
  Y : ℝ
  interpolation : ℝ → ℝ
  heightCutoff : ℝ → ℝ
  scalar : KWCoordinateLaplacian.Point → ℝ

def center (d : Data) (j : Fin 2) : ℝ := if j = 0 then d.a else -d.a

/-- Literal support/value hypotheses on the supplied cutoffs and profiles. -/
def ValidData (d : Data) : Prop :=
  0 < d.a ∧ 0 < d.r1 ∧ d.r1 < d.r2 ∧ d.r2 < d.a/4 ∧ 0 < d.Y ∧
  (∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (d.profile j) ∧ HasCompactSupport (d.profile j)) ∧
  (∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (d.planarCutoff j) ∧
    ∀ z : ℝ × ℝ, 0 ≤ d.planarCutoff j z ∧ d.planarCutoff j z ≤ 1 ∧
      ((z.1-center d j)^2+z.2^2 ≤ d.r1^2 → d.planarCutoff j z=1) ∧
      (d.r2^2 ≤ (z.1-center d j)^2+z.2^2 → d.planarCutoff j z=0)) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) d.interpolation ∧ ContDiff ℝ (∞ : WithTop ℕ∞) d.heightCutoff ∧
  (∀ y, 0 ≤ d.interpolation y ∧ d.interpolation y ≤ 1 ∧
    (y ≤ d.Y → d.interpolation y=1) ∧ (2*d.Y ≤ y → d.interpolation y=0)) ∧
  (∀ y, 0 ≤ d.heightCutoff y ∧ d.heightCutoff y ≤ 1 ∧
    (y ≤ 3*d.Y → d.heightCutoff y=1) ∧ (4*d.Y ≤ y → d.heightCutoff y=0))

def boundaryPoint (p : Point) : BoundaryPoint := ![p 0,p 1,p 2]
def extendPoint (q : BoundaryPoint) (y : ℝ) : Point := ![q 0,q 1,q 2,y]
def basis (i : Fin 3) : BoundaryPoint := Pi.single i 1
def dot (v w : BoundaryPoint) : ℝ := ∑ i, v i*w i
def euclideanNorm (v : BoundaryPoint) : ℝ := Real.sqrt (dot v v)
def normalize (v : BoundaryPoint) : BoundaryPoint := (euclideanNorm v)⁻¹ • v

def alpha (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) : ℝ :=
  Real.sqrt (1+(s j * deriv (d.profile j) t)^2)
def gamma (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) : BoundaryPoint :=
  ![t,center d j,s j*d.profile j t]
def normal (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ) : BoundaryPoint :=
  (alpha d s j t)⁻¹ • ![-s j*deriv (d.profile j) t,0,1]
def fermiMap (d : Data) (s : Amplitude) (j : Fin 2) (q : BoundaryPoint) : BoundaryPoint :=
  gamma d s j (q 0)+(q 1-center d j) • basis 1+q 2 • normal d s j (q 0)
def psi (d : Data) (s : Amplitude) (q : BoundaryPoint) : BoundaryPoint :=
  q+∑ j : Fin 2, d.planarCutoff j (q 1,q 2) • (fermiMap d s j q-q)
def collarMap (d : Data) (s : Amplitude) (p : Point) : Point :=
  extendPoint (psi d s (boundaryPoint p)) (p 3)
def alignment (d : Data) (s : Amplitude) (p : Point) : Point :=
  extendPoint (psi d ((d.heightCutoff (p 3)) • s) (boundaryPoint p)) (p 3)

def column (d : Data) (s : Amplitude) (q : BoundaryPoint) (i : Fin 3) : BoundaryPoint :=
  fderiv ℝ (psi d s) q (basis i)
def firstFrame (d : Data) (s : Amplitude) (q : BoundaryPoint) : BoundaryPoint :=
  normalize (column d s q 0)
def secondRemainder (d : Data) (s : Amplitude) (q : BoundaryPoint) : BoundaryPoint :=
  column d s q 1-dot (firstFrame d s q) (column d s q 1) • firstFrame d s q
def secondFrame (d : Data) (s : Amplitude) (q : BoundaryPoint) : BoundaryPoint :=
  normalize (secondRemainder d s q)
def thirdRemainder (d : Data) (s : Amplitude) (q : BoundaryPoint) : BoundaryPoint :=
  column d s q 2-dot (firstFrame d s q) (column d s q 2) • firstFrame d s q-
    dot (secondFrame d s q) (column d s q 2) • secondFrame d s q
def frame (d : Data) (s : Amplitude) (q : BoundaryPoint) : Fin 3 → BoundaryPoint :=
  ![firstFrame d s q,secondFrame d s q,normalize (thirdRemainder d s q)]

/-- Physical coordinate rows, orthonormal-frame columns. -/
def frameMatrix3 (d : Data) (s : Amplitude) (q : BoundaryPoint) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i a => frame d s q a i
def frameMatrix4 (d : Data) (s : Amplitude) (p : Point) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Q := frameMatrix3 d s (boundaryPoint p)
  ![![Q 0 0,Q 0 1,Q 0 2,0],![Q 1 0,Q 1 1,Q 1 2,0],
    ![Q 2 0,Q 2 1,Q 2 2,0],![0,0,0,1]]
def theta (d : Data) (s : Amplitude) (q : BoundaryPoint) (a i : Fin 3) : ℝ :=
  dot (frame d s q a) (column d s q i)
def omega (d : Data) (s : Amplitude) (q : BoundaryPoint) (a b i : Fin 3) : ℝ :=
  dot (frame d s q a) (fderiv ℝ (fun z => frame d s z b) q (basis i))

def ValidGeometry (d : Data) (s : Amplitude) : Prop :=
  Function.Bijective (collarMap d s) ∧ Function.Bijective (alignment d s) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) (collarMap d s) ∧ ContDiff ℝ (∞ : WithTop ℕ∞) (Function.invFun (collarMap d s)) ∧
  ContDiff ℝ (∞ : WithTop ℕ∞) (alignment d s) ∧ ContDiff ℝ (∞ : WithTop ℕ∞) (Function.invFun (alignment d s)) ∧
  ∀ q, 0 < Matrix.det (fun i j => column d s q j i) ∧
    0 < euclideanNorm (column d s q 0) ∧ 0 < euclideanNorm (secondRemainder d s q) ∧
      0 < euclideanNorm (thirdRemainder d s q)

def roots (d : Data) : List (ℝ × ℝ) := [(d.a,0),(-d.a,0)]
def U (d : Data) := KWScalarCoordinateBridge.liftSpatial d.scalar
def Pr (d : Data) := KWScalarCoordinateBridge.polyRe (roots d)
def Pi (d : Data) := KWScalarCoordinateBridge.polyIm (roots d)
def staticBackground (d : Data) : Correction :=
  (KWStaticKWReconstruction.connection (U d),KWStaticKWReconstruction.higgs (U d) (Pr d) (Pi d))
def distance (d : Data) (j : Fin 2) (p : Point) : ℝ :=
  Real.sqrt ((p 1-center d j)^2+(p 2)^2+(p 3)^2)
def distanceProduct (d : Data) (p : Point) : ℝ := distance d 0 p*distance d 1 p
def M1 (d : Data) (p : Point) : KWSU2Coordinates.Vec := ![0,Pr d p,Pi d p]
def M2 (d : Data) (p : Point) : KWSU2Coordinates.Vec := ![0,-Pi d p,Pr d p]
def T : KWSU2Coordinates.Vec := ![1,0,0]
def extendCovector (v : Fin 3 → ℝ) : Fin 4 → ℝ := ![v 0,v 1,v 2,0]
def collar (d : Data) (s : Amplitude) : Correction :=
  (fun p i => (staticBackground d).1 p i+
    (extendCovector (omega d s (boundaryPoint p) 1 0) i / distanceProduct d p) • M2 d p+
    extendCovector (omega d s (boundaryPoint p) 2 1) i • T+
    (extendCovector (omega d s (boundaryPoint p) 0 2) i / distanceProduct d p) • M1 d p,
   fun p i => (KWStaticKWReconstruction.gradient (U d) 2 p *
      extendCovector (theta d s (boundaryPoint p) 0) i) • T+
    (Real.exp (-U d p)*extendCovector (theta d s (boundaryPoint p) 1) i) • M1 d p+
    (Real.exp (-U d p)*extendCovector (theta d s (boundaryPoint p) 2) i) • M2 d p)
def physicalCollar (d : Data) (s : Amplitude) : Correction :=
  correctionPullback (Function.invFun (collarMap d s)) (collar d s)
def approximation (d : Data) (s : Amplitude) : Correction :=
  (fun p => d.interpolation (p 3) • (physicalCollar d s).1 p+
      (1-d.interpolation (p 3)) • (staticBackground d).1 p,
   fun p => d.interpolation (p 3) • (physicalCollar d s).2 p+
      (1-d.interpolation (p 3)) • (staticBackground d).2 p)

/-- Ordinary data are interpreted off the roots; these total definitions do
not give boundary meaning to their values at a zero polynomial. -/
def boundaryModulus (d : Data) (q : BoundaryPoint) : ℝ :=
  Real.sqrt ((Pr d (extendPoint q 0))^2+(Pi d (extendPoint q 0))^2)
def boundaryT1 (d : Data) (q : BoundaryPoint) : KWSU2Coordinates.Vec :=
  (boundaryModulus d q)⁻¹ • M1 d (extendPoint q 0)
def boundaryT2 (d : Data) (q : BoundaryPoint) : KWSU2Coordinates.Vec :=
  (boundaryModulus d q)⁻¹ • M2 d (extendPoint q 0)
def phaseDifferential (d : Data) (q : BoundaryPoint) (i : Fin 3) : ℝ :=
  (Pr d (extendPoint q 0)*KWStaticKWDerivatives.coordDeriv (Pi d) (extendPoint q 0) i.castSucc-
    Pi d (extendPoint q 0)*KWStaticKWDerivatives.coordDeriv (Pr d) (extendPoint q 0) i.castSucc)/
    ((Pr d (extendPoint q 0))^2+(Pi d (extendPoint q 0))^2)
/-- Raw chart covector components, not an orthonormal physical-frame read. -/
def ordinaryTau (d : Data) (s : Amplitude) (q : BoundaryPoint) : KWStaticKWAlgebra.Fields :=
  fun i => extendCovector (theta d s q 0) i • T+
    extendCovector (theta d s q 1) i • boundaryT1 d q+
    extendCovector (theta d s q 2) i • boundaryT2 d q
def ordinaryB (d : Data) (s : Amplitude) (q : BoundaryPoint) : Fin 3 → KWSU2Coordinates.Vec :=
  fun i => (-phaseDifferential d q i) • T+omega d s q 1 0 i • boundaryT2 d q+
    omega d s q 2 1 i • T+omega d s q 0 2 i • boundaryT1 d q

theorem fermiMap_zero (d : Data) (j : Fin 2) (q : BoundaryPoint) : fermiMap d 0 j q = q := by
  have hb : basis 1 = ![0,1,0] := by
    funext i
    fin_cases i <;> simp [basis,Pi.single_apply]
  funext i
  fin_cases i <;> simp [fermiMap,gamma,normal,alpha,hb,Pi.smul_apply]

theorem psi_zero (d : Data) : psi d 0 = id := by
  funext q
  simp [psi,fermiMap_zero]

theorem collarMap_zero (d : Data) : collarMap d 0 = id := by
  funext p i
  fin_cases i <;> simp [collarMap,psi_zero,extendPoint,boundaryPoint]

theorem alignment_zero (d : Data) : alignment d 0 = id := by
  funext p i
  fin_cases i <;> simp [alignment,psi_zero,extendPoint,boundaryPoint]

theorem alignment_height (d : Data) (s : Amplitude) (p : Point) : alignment d s p 3 = p 3 := by
  simp [alignment,extendPoint]

theorem collarMap_height (d : Data) (s : Amplitude) (p : Point) : collarMap d s p 3 = p 3 := by
  simp [collarMap,extendPoint]

theorem aligned_zero_pullback (d : Data) (v : Correction) : correctionPullback (alignment d 0) v = v := by
  rw [alignment_zero,correctionPullback_id]

private theorem dot_basis (i j : Fin 3) : dot (basis i) (basis j) = if i=j then 1 else 0 := by
  simp [dot,basis,Pi.single_apply,eq_comm]

private theorem normalize_basis (i : Fin 3) : normalize (basis i) = basis i := by
  simp [normalize,euclideanNorm,dot_basis]

theorem column_zero (d : Data) (q : BoundaryPoint) (i : Fin 3) : column d 0 q i = basis i := by
  simp [column,psi_zero]

theorem frame_zero (d : Data) (q : BoundaryPoint) (a : Fin 3) : frame d 0 q a = basis a := by
  fin_cases a <;>
    simp [frame,firstFrame,secondFrame,secondRemainder,thirdRemainder,column_zero,
      normalize_basis,dot_basis]

theorem theta_zero (d : Data) (q : BoundaryPoint) (a i : Fin 3) :
    theta d 0 q a i = if a=i then 1 else 0 := by
  simp [theta,frame_zero,column_zero,dot_basis]

theorem omega_zero (d : Data) (q : BoundaryPoint) (a b i : Fin 3) : omega d 0 q a b i = 0 := by
  have he : (fun z => frame d 0 z b) = fun _ : BoundaryPoint => basis b := by
    funext z
    exact frame_zero d z b
  simp [omega,he,dot]

theorem frameMatrix3_zero (d : Data) (q : BoundaryPoint) : frameMatrix3 d 0 q = 1 := by
  ext i j
  simp [frameMatrix3,frame_zero,basis,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem frameMatrix4_zero (d : Data) (p : Point) : frameMatrix4 d 0 p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameMatrix4,frameMatrix3_zero]

theorem collar_zero (d : Data) : collar d 0 = staticBackground d := by
  apply Prod.ext
  · funext p i k
    fin_cases i <;> simp [collar,omega_zero,extendCovector]
  · funext p i k
    fin_cases i <;> fin_cases k <;>
      simp [collar,theta_zero,extendCovector,T,M1,M2,staticBackground,
        KWStaticKWReconstruction.higgs,KWStaticKWDerivatives.reconstructedPhi,
        KWStaticKWAlgebra.staticPhi,Pi.smul_apply]

private theorem invFun_id : Function.invFun (id : Point → Point) = id := by
  funext p
  exact Function.leftInverse_invFun Function.injective_id p

theorem physicalCollar_zero (d : Data) : physicalCollar d 0 = staticBackground d := by
  rw [physicalCollar,collarMap_zero,invFun_id,correctionPullback_id,collar_zero]

theorem approximation_zero (d : Data) : approximation d 0 = staticBackground d := by
  apply Prod.ext <;> funext p i k <;>
    simp [approximation,physicalCollar_zero,Pi.smul_apply]

private theorem dot_comm (v w : BoundaryPoint) : dot v w = dot w v := by
  simp [dot,mul_comm]
private theorem dot_smul_left (a : ℝ) (v w : BoundaryPoint) : dot (a • v) w = a*dot v w := by
  simp [dot,Finset.mul_sum,mul_assoc]
private theorem dot_smul_right (a : ℝ) (v w : BoundaryPoint) : dot v (a • w) = a*dot v w := by
  rw [dot_comm,dot_smul_left,dot_comm w v]
private theorem dot_sub_right (u v w : BoundaryPoint) : dot u (v-w) = dot u v-dot u w := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]
private theorem norm_square (v : BoundaryPoint) : euclideanNorm v ^ 2 = dot v v := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
private theorem normalized_unit (v : BoundaryPoint) (hv : 0 < euclideanNorm v) :
    dot (normalize v) (normalize v) = 1 := by
  rw [normalize,dot_smul_left,dot_smul_right,← norm_square]
  field_simp
  ring

theorem frame_inner (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (h0 : 0 < euclideanNorm (column d s q 0))
    (h1 : 0 < euclideanNorm (secondRemainder d s q))
    (h2 : 0 < euclideanNorm (thirdRemainder d s q)) (a b : Fin 3) :
    dot (frame d s q a) (frame d s q b) = if a=b then 1 else 0 := by
  have h00 : dot (firstFrame d s q) (firstFrame d s q) = 1 := normalized_unit _ h0
  have h11 : dot (secondFrame d s q) (secondFrame d s q) = 1 := normalized_unit _ h1
  have h22 := normalized_unit _ h2
  have h01r : dot (firstFrame d s q) (secondRemainder d s q) = 0 := by
    rw [secondRemainder,dot_sub_right,dot_smul_right,h00]
    ring
  have h01 : dot (firstFrame d s q) (secondFrame d s q) = 0 := by
    rw [secondFrame,normalize,dot_smul_right,h01r,mul_zero]
  have h10 : dot (secondFrame d s q) (firstFrame d s q) = 0 := by rw [dot_comm,h01]
  have h02r : dot (firstFrame d s q) (thirdRemainder d s q) = 0 := by
    rw [thirdRemainder,dot_sub_right,dot_sub_right,dot_smul_right,dot_smul_right,h00,h01]
    ring
  have h12r : dot (secondFrame d s q) (thirdRemainder d s q) = 0 := by
    rw [thirdRemainder,dot_sub_right,dot_sub_right,dot_smul_right,dot_smul_right,h10,h11]
    ring
  have h02 : dot (firstFrame d s q) (normalize (thirdRemainder d s q)) = 0 := by
    rw [normalize,dot_smul_right,h02r,mul_zero]
  have h12 : dot (secondFrame d s q) (normalize (thirdRemainder d s q)) = 0 := by
    rw [normalize,dot_smul_right,h12r,mul_zero]
  have h20 := (dot_comm (normalize (thirdRemainder d s q)) (firstFrame d s q)).trans h02
  have h21 := (dot_comm (normalize (thirdRemainder d s q)) (secondFrame d s q)).trans h12
  fin_cases a <;> fin_cases b <;> simp [frame,h00,h11,h22,h01,h10,h02,h20,h12,h21]

theorem frameMatrix3_orthogonal (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (h0 : 0 < euclideanNorm (column d s q 0))
    (h1 : 0 < euclideanNorm (secondRemainder d s q))
    (h2 : 0 < euclideanNorm (thirdRemainder d s q)) :
    (frameMatrix3 d s q).transpose * frameMatrix3 d s q = 1 := by
  ext a b
  exact frame_inner d s q h0 h1 h2 a b

theorem frameMatrix4_orthogonal (d : Data) (s : Amplitude) (p : Point)
    (h0 : 0 < euclideanNorm (column d s (boundaryPoint p) 0))
    (h1 : 0 < euclideanNorm (secondRemainder d s (boundaryPoint p)))
    (h2 : 0 < euclideanNorm (thirdRemainder d s (boundaryPoint p))) :
    (frameMatrix4 d s p).transpose * frameMatrix4 d s p = 1 := by
  have hh := frame_inner d s (boundaryPoint p) h0 h1 h2
  have h00 := hh 0 0; have h01 := hh 0 1; have h02 := hh 0 2
  have h10 := hh 1 0; have h11 := hh 1 1; have h12 := hh 1 2
  have h20 := hh 2 0; have h21 := hh 2 1; have h22 := hh 2 2
  simp [dot,Fin.sum_univ_succ] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp_all [Matrix.mul_apply,Matrix.transpose_apply,frameMatrix4,frameMatrix3,Fin.sum_univ_succ]

theorem inverse_collarMap_height (d : Data) (s : Amplitude)
    (h : Function.Surjective (collarMap d s)) (p : Point) :
    Function.invFun (collarMap d s) p 3 = p 3 := by
  have he := congrArg (fun q : Point => q 3) (Function.rightInverse_invFun h p)
  simpa only [collarMap_height] using he

theorem inverse_alignment_height (d : Data) (s : Amplitude)
    (h : Function.Surjective (alignment d s)) (p : Point) :
    Function.invFun (alignment d s) p 3 = p 3 := by
  have he := congrArg (fun q : Point => q 3) (Function.rightInverse_invFun h p)
  simpa only [alignment_height] using he

theorem ValidGeometry_zero (d : Data) : ValidGeometry d 0 := by
  simp only [ValidGeometry,collarMap_zero,alignment_zero,invFun_id]
  refine ⟨Function.bijective_id,Function.bijective_id,contDiff_id,contDiff_id,
    contDiff_id,contDiff_id,?_⟩
  intro q
  have hm : (fun i j => column d 0 q j i) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    simp [column_zero,basis,Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [hm]
  simp [secondRemainder,thirdRemainder,firstFrame,secondFrame,column_zero,
    normalize_basis,euclideanNorm,dot_basis]

theorem ordinaryTau_zero (d : Data) (q : BoundaryPoint) :
    ordinaryTau d 0 q = ![T,boundaryT1 d q,boundaryT2 d q,0] := by
  funext i k
  fin_cases i <;> simp [ordinaryTau,theta_zero,extendCovector]

theorem ordinaryB_zero (d : Data) (q : BoundaryPoint) (i : Fin 3) :
    ordinaryB d 0 q i = (-phaseDifferential d q i) • T := by
  simp [ordinaryB,omega_zero]

end KWTargetApproximation
