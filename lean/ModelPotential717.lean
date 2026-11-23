import CoreDifferential717
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
namespace KWKerRealSourceBindCore717
open Set MeasureTheory Matrix

/-- The homogeneous m=2 denominator before restriction to R=1.
Taubes II.1.2, p10; C1-BRIDGE fixed interpretation. -/
noncomputable def modelQ (q : Space) : ℝ := q 0 ^ 2 + q 1 ^ 2 + (4/3 : ℝ)*q 2 ^ 2
/-- Connection coefficients in the ORIGINAL product frame, coordinates x,w,y.
The time component is zero. Rationals are evaluated only at y>0 for source use.
Taubes II.1.2, m=2: A-theta0=(x dw-w dx)sigma3/Q. -/
noncomputable def modelConnection (q : Space) (i : Fin 3) : Space :=
  ![-q 1 / modelQ q, q 0 / modelQ q, 0] i • sigma 2
/-- Higgs fields in the same orthonormal sigma basis. The first two rows are
the real/imaginary expansion of a1-i*a2=-(x+i*w)^2*(sigma1-i*sigma2)/(2*y*Q).
Taubes II.1.2, p10, specialized at m=2. -/
noncomputable def modelHiggs (q : Space) (i : Fin 3) : Space :=
  ![-((q 0^2-q 1^2) / (2*q 2*modelQ q)) • sigma 0
      - ((2*q 0*q 1) / (2*q 2*modelQ q)) • sigma 1,
    ((2*q 0*q 1) / (2*q 2*modelQ q)) • sigma 0
      - ((q 0^2-q 1^2) / (2*q 2*modelQ q)) • sigma 1,
    -((q 0^2+q 1^2+4*q 2^2) / (2*q 2*modelQ q)) • sigma 2] i
/-- Spatial partial derivative in the unit sigma-coordinate direction.
The same Euclidean coordinate vector is used for the base, not a Lie action. -/
noncomputable def modelPartial (f : Space → Space) (q : Space) (i : Fin 3) : Space :=
  fderiv ℝ f q (sigma i)
/-- Covariant derivative of the m=2 Higgs coefficients in the original frame. -/
noncomputable def modelHiggsDeriv (q : Space) (i j : Fin 3) : Space :=
  modelPartial (fun z => modelHiggs z j) q i +
    taubesBracket (modelConnection q i) (modelHiggs q j)
/-- Curvature F_ij=partial_i A_j-partial_j A_i+[A_i,A_j].
Thus E1=F_yx, E2=F_yw, B3=F_xw in Taubes p15. -/
noncomputable def modelCurvature (q : Space) (i j : Fin 3) : Space :=
  modelPartial (fun z => modelConnection z j) q i -
  modelPartial (fun z => modelConnection z i) q j +
  taubesBracket (modelConnection q i) (modelConnection q j)
/-- Literal Lie-valued coefficient matrix of X, Taubes II.2.7, p15.
Eight-factor order is (b1,b2,b3,bt,c1,c2,c3,ct) of I.1.5.
Every entry acts by commutation, NOT by multiplication as a scalar. -/
noncomputable def Xcoeff (q : Space) : Matrix (Fin 8) (Fin 8) Space :=
  let E1 := modelCurvature q 2 0
  let E2 := modelCurvature q 2 1
  let B3 := modelCurvature q 0 1
  let A11 := modelHiggsDeriv q 0 0
  let A12 := modelHiggsDeriv q 0 1
  let A21 := modelHiggsDeriv q 1 0
  let A22 := modelHiggsDeriv q 1 1
  let a1 := modelHiggs q 0
  let a2 := modelHiggs q 1
  let a3 := modelHiggs q 2
  !![0, -2 • B3, 0, 2 • E1, -A11, -A12, 2 • E2, 0;
     2 • B3, 0, 0, 2 • E2, -A21, -A22, -2 • E1, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     -2 • E1, -2 • E2, 0, 0, 2 • taubesBracket a2 a3,
       2 • taubesBracket a3 a1, 2 • taubesBracket a1 a2 - 2 • B3, 0;
     A11, A12, 0, 2 • taubesBracket a3 a2, 0,
       2 • taubesBracket a2 a1, 2 • taubesBracket a3 a1, 0;
     A21, A22, 0, 2 • taubesBracket a1 a3, 2 • taubesBracket a1 a2,
       0, 2 • taubesBracket a3 a2, 0;
     -2 • E2, 2 • E1, 0, 2 • taubesBracket a2 a1 + 2 • B3,
       2 • taubesBracket a1 a3, 2 • taubesBracket a2 a3, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]
/-- Matrix of v ↦ [a,v] in the orthonormal source basis; minus twice cross. -/
noncomputable def adMatrix (a : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 2*a 2, -2*a 1; -2*a 2, 0, 2*a 0; 2*a 1, -2*a 0, 0]
/-- Literal X as a real 24 by 24 matrix, with the source factor order. -/
noncomputable def Xmatrix (q : Space) :
    Matrix (Fin 8 × Fin 3) (Fin 8 × Fin 3) ℝ :=
  fun r c => adMatrix (Xcoeff q r.1 c.1) r.2 c.2
/-- Sum_i [a_i,[v,a_i]] = -sum_i ad(a_i)^2. The inner commutator
has v in its FIRST slot; changing this sign changes the potential. -/
noncomputable def adjointPotentialMatrix (q : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  -∑ i : Fin 3, adMatrix (modelHiggs q i) * adMatrix (modelHiggs q i)
/-- The source W in its original Bochner frame, before any U transformation.
Taubes p28 lines 7--15: W=sum_i[a_i,[.,a_i]]+X, with X=II.2.7. -/
noncomputable def Wmatrix (q : Space) :
    Matrix (Fin 8 × Fin 3) (Fin 8 × Fin 3) ℝ :=
  fun r c => (if r.1 = c.1 then adjointPotentialMatrix q r.2 c.2 else 0) + Xmatrix q r c
/-- A concrete Euclidean-fibre endomorphism; finite-dimensional continuity is
proved by Mathlib, and does not change the Euclidean operator norm to a Pi norm. -/
noncomputable def W2 (p : Splus) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((EuclideanSpace.equiv (Fin 8 × Fin 3) ℝ).symm.toLinearMap.comp
      ((Matrix.toLin' (Wmatrix p.val.val)).comp
        (EuclideanSpace.equiv (Fin 8 × Fin 3) ℝ).toLinearMap))
/-- CLOSED I-W literature proposition at the m=2 source potential.
No nonnegativity is asserted; the lower bound has an unspecified constant.
This is a Prop definition, not a new axiom or proof of its truth. -/
noncomputable def IW : Prop :=
  KWKerRealImports715.AngularPotentialBounds (fun p : Splus => tau p.val) W2

theorem modelConnection_y_zero (q : Space) : modelConnection q 2 = 0 := by
  simp [modelConnection]
theorem modelQ_north : modelQ northVec = 4/3 := by
  norm_num [modelQ, northVec, Fin.ext_iff]
theorem modelQ_equator : modelQ equatorVec = 1 := by
  norm_num [modelQ, equatorVec, Fin.ext_iff]
theorem modelHiggs_north_1 : modelHiggs northVec 0 = 0 := by
  norm_num [modelHiggs, northVec, Fin.ext_iff]
theorem modelHiggs_north_2 : modelHiggs northVec 1 = 0 := by
  norm_num [modelHiggs, northVec, Fin.ext_iff]
theorem modelHiggs_north_3 : modelHiggs northVec 2 = -(3/2 : ℝ) • sigma 2 := by
  norm_num [modelHiggs, modelQ, northVec, Fin.ext_iff] <;> rfl

end KWKerRealSourceBindCore717
