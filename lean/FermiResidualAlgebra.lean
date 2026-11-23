import StaticKWAlgebra

/-! Finite nonholonomic Fermi-core algebra in the orientation (t,x,w,y).

This module does not identify its supplied frame derivatives with derivatives
of the actual approximation. That geometric/source bridge remains separate.
The main theorem exposes the full frame, scalar-jet and holomorphicity inputs;
no scalar PDE or residual estimate is assumed. In particular the scalar defect
survives in row12. The seventh row is physical NEGATIVE codivergence.
-/
noncomputable section
namespace KWTargetFermiResidual
open KWStaticKWAlgebra

abbrev Structure := Fin 4 → Fin 4 → Fin 4 → ℝ

/-- C i j k is the coefficient of e_k in [e_i,e_j]. -/
def frameCurvature (C : Structure) (A : Fields) (dA : Jets) (i j : Fin 4) : Vec :=
  curvature A dA i j-∑ k : Fin 4, (C i j k) • A k

def frameExterior (C : Structure) (A Phi : Fields) (dPhi : Jets) (i j : Fin 4) : Vec :=
  KWStaticKWAlgebra.exterior A Phi dPhi i j-∑ k : Fin 4, (C i j k) • Phi k

/-- Hodge is the certified positive-orientation orthonormal-frame Hodge matrix;
it is not a Cartesian-coordinate claim about a nonorthonormal coframe. -/
def frameKWRow (C : Structure) (A Phi : Fields) (dA dPhi : Jets) (i j : Fin 4) : Vec :=
  frameCurvature C A dA i j-bracket (Phi i) (Phi j)+hodge (frameExterior C A Phi dPhi) i j

/-- The extra summand is minus the divergence of each frame vector times Phi_i. -/
def frameCodivergence (div : Fin 4 → ℝ) (A Phi : Fields) (dPhi : Jets) : Vec :=
  codivergence A Phi dPhi-∑ i : Fin 4, (div i) • Phi i

def frameSource (C : Structure) (div : Fin 4 → ℝ) (A Phi : Fields) (dA dPhi : Jets) :
    Fin 7 → Vec :=
  ![frameKWRow C A Phi dA dPhi 0 1,frameKWRow C A Phi dA dPhi 0 2,
    frameKWRow C A Phi dA dPhi 0 3,frameKWRow C A Phi dA dPhi 1 2,
    frameKWRow C A Phi dA dPhi 1 3,frameKWRow C A Phi dA dPhi 2 3,
    frameCodivergence div A Phi dPhi]

def T : Vec := ![1,0,0]

/-- d theta0=c theta0 wedge theta2, hence [e0,e2]=-c e0. -/
def fermiStructure (c : ℝ) : Structure :=
  fun i j k => if i=0 ∧ j=2 ∧ k=0 then -c else
    if i=2 ∧ j=0 ∧ k=0 then c else 0

def fermiDivergences (c : ℝ) : Fin 4 → ℝ := ![0,0,-c,0]

def fermiA (c : ℝ) (J g : Vec) : Fields :=
  ![(-c) • J,![g 1,0,0],![-g 0,0,0],0]

/-- Supplied frame derivatives of A. The c^2 term is e2(c)=c^2;
e1(c)=e3(c)=0. The time derivative of A0 is arbitrary and drops out.
H i j is the derivative of g_i in spatial direction j (x,w,y). -/
def fermiDA (c : ℝ) (J : Vec) (dJ : Fin 3 → Vec) (timeA : Vec)
    (H : Fin 3 → Fin 3 → ℝ) : Jets :=
  ![![timeA,0,0,0],
    ![(-c) • dJ 0,![H 1 0,0,0],![-H 0 0,0,0],0],
    ![(-c^2) • J+(-c) • dJ 1,![H 1 1,0,0],![-H 0 1,0,0],0],
    ![(-c) • dJ 2,![H 1 2,0,0],![-H 0 2,0,0],0]]

set_option maxHeartbeats 0 in
/-- All seven off-shell identities under explicit nonholonomic and jet inputs.
`staticPhi/staticDPhi` encode Phi=(g_y T,h M1,h M2,0), spatial h_j=-h g_j,
polynomial y derivatives zero, and time derivatives of the fixed scalar and
polynomial zero. Actual U would have h=exp(-U); no realization is asserted here.
The actual frame bridge must prove hC,hdiv,hA,hPhi,hdA,hdPhi and the jet premises.
Neither a Cartesian source identification nor an analytic estimate follows
from this finite theorem alone. J and its spatial derivatives are arbitrary. -/
theorem fermi_rows (c h pr pi : ℝ) (g J : Vec) (dJ : Fin 3 → Vec) (timeA : Vec)
    (H : Fin 3 → Fin 3 → ℝ) (pxr pxi pwr pwi : ℝ)
    (C : Structure) (div : Fin 4 → ℝ) (A Phi : Fields) (dA dPhi : Jets)
    (hC : C=fermiStructure c) (hdiv : div=fermiDivergences c)
    (hA : A=fermiA c J g) (hPhi : Phi=staticPhi h pr pi g)
    (hdA : dA=fermiDA c J dJ timeA H)
    (hdPhi : dPhi=staticDPhi h pr pi g H pxr pxi pwr pwi)
    (hcr1 : pwr= -pxi) (hcr2 : pwi=pxr)
    (hmx : H 2 0=H 0 2) (hmw : H 2 1=H 1 2) :
    frameSource C div A Phi dA dPhi =
      ![c • (dJ 0-(g 1) • bracket J T),
        c • (dJ 1+(g 0) • bracket J T),
        c • dJ 2,
        (-scalarJet h pr pi H) • T,
        (-c) • ((g 2) • T-bracket J (Phi 2)),
        (-c) • bracket J (Phi 1),
        c • (Phi 2+bracket J ((g 2) • T))] := by
  subst C div A Phi dA dPhi
  ext row k
  fin_cases row <;> fin_cases k <;>
    simp [frameSource,frameKWRow,frameCurvature,frameExterior,frameCodivergence,
      fermiStructure,fermiDivergences,fermiA,fermiDA,T,curvature,
      KWStaticKWAlgebra.exterior,hodge,codivergence,bracket,staticPhi,staticDPhi,
      spatialDPhi,scalarJet,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,
      hcr1,hcr2,hmx,hmw] <;> ring

/-- Actual regularizers proportional to M1 commute with B1. This is the
additional finite input that sets the displayed Q23 commutator to zero. -/
theorem parallel_regularizer_commutes (j h pr pi : ℝ) (g : Vec) :
    bracket (j • (![0,pr,pi] : Vec)) (staticPhi h pr pi g 1)=0 := by
  ext k
  fin_cases k <;> simp [bracket,staticPhi] <;> ring

/-- Deleting the commutator structure leaves a nonzero row02 even for these
simple supplied jets. This is an algebraic control, not a field realization. -/
theorem omitted_structure_control :
    let J : Vec := ![0,1,0]
    let A := fermiA 1 J 0
    let Phi := staticPhi 1 1 0 0
    let dA := fermiDA 1 J 0 0 0
    let dPhi := staticDPhi 1 1 0 0 0 0 0 0 0
    frameKWRow (fermiStructure 1) A Phi dA dPhi 0 2=0 ∧
      frameKWRow 0 A Phi dA dPhi 0 2=J := by
  dsimp only
  constructor <;> ext k <;> fin_cases k <;>
    simp [frameKWRow,frameCurvature,frameExterior,fermiStructure,fermiA,
      fermiDA,curvature,KWStaticKWAlgebra.exterior,hodge,bracket,staticPhi,
      staticDPhi,spatialDPhi,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;> norm_num

/-- The same structure also enters the starred Higgs exterior derivative;
omitting it changes Q13 by +T in this fixture. -/
theorem omitted_higgs_structure_control :
    let J : Vec := ![0,1,0]
    let g : Vec := ![0,0,1]
    let A := fermiA 1 J g
    let Phi := staticPhi 1 1 0 g
    let dA := fermiDA 1 J 0 0 0
    let dPhi := staticDPhi 1 1 0 g 0 0 0 0 0
    frameKWRow (fermiStructure 1) A Phi dA dPhi 1 3=0 ∧
      frameKWRow 0 A Phi dA dPhi 1 3=T := by
  dsimp only
  constructor <;> ext k <;> fin_cases k <;>
    simp [frameKWRow,frameCurvature,frameExterior,fermiStructure,fermiA,
      fermiDA,curvature,KWStaticKWAlgebra.exterior,hodge,bracket,staticPhi,
      staticDPhi,spatialDPhi,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,T] <;> norm_num

/-- Omitting div(e2) changes the physical negative-codivergence row. -/
theorem omitted_frame_divergence_control :
    let J : Vec := ![0,1,0]
    let A := fermiA 1 J 0
    let Phi := staticPhi 1 1 0 0
    let dPhi := staticDPhi 1 1 0 0 0 0 0 0 0
    frameCodivergence (fermiDivergences 1) A Phi dPhi=(![0,0,1] : Vec) ∧
      frameCodivergence 0 A Phi dPhi=0 := by
  dsimp only
  constructor <;> ext k <;> fin_cases k <;>
    simp [frameCodivergence,fermiDivergences,fermiA,codivergence,bracket,
      staticPhi,staticDPhi,spatialDPhi,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] <;> norm_num

end KWTargetFermiResidual
