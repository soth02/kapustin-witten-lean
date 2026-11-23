import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Full Cartesian KW component algebra in the oriented real su(2) basis
[T,X]=Y, [X,Y]=T, [Y,T]=X. Derivative arrays are freely supplied jets;
this file makes no assertion that they are actual derivatives of functions.
Coordinates are (t,x,w,y), with positive orientation in that order. -/
noncomputable section
namespace KWStaticKWAlgebra

abbrev Vec := Fin 3 → ℝ
abbrev Fields := Fin 4 → Vec
abbrev Jets := Fin 4 → Fin 4 → Vec

def bracket (a b : Vec) : Vec :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def curvature (A : Fields) (dA : Jets) (i j : Fin 4) : Vec :=
  dA i j-dA j i+bracket (A i) (A j)

def exterior (A Phi : Fields) (dPhi : Jets) (i j : Fin 4) : Vec :=
  dPhi i j-dPhi j i+bracket (A i) (Phi j)-bracket (A j) (Phi i)

/-- Positive-orientation Euclidean Hodge star on an antisymmetric two-form. -/
def hodge (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) : Vec :=
  (![![0, B 2 3, -B 1 3, B 1 2],
      ![-B 2 3, 0, B 0 3, -B 0 2],
      ![B 1 3, -B 0 3, 0, B 0 1],
      ![-B 1 2, B 0 2, -B 0 1, 0]] : Fin 4 → Fin 4 → Vec) i j

def kwRow (A Phi : Fields) (dA dPhi : Jets) (i j : Fin 4) : Vec :=
  curvature A dA i j-bracket (Phi i) (Phi j)+hodge (exterior A Phi dPhi) i j

/-- The actual codivergence sign convention, the negative of the script's divergence row. -/
def codivergence (A Phi : Fields) (dPhi : Jets) : Vec :=
  -(dPhi 0 0+bracket (A 0) (Phi 0)+
    (dPhi 1 1+bracket (A 1) (Phi 1))+
    (dPhi 2 2+bracket (A 2) (Phi 2))+
    (dPhi 3 3+bracket (A 3) (Phi 3)))

def staticA (g : Vec) : Fields := ![0, ![g 1,0,0], ![-g 0,0,0], 0]

def staticPhi (h p q : ℝ) (g : Vec) : Fields :=
  ![![g 2,0,0], ![0,h*p,h*q], ![0,-h*q,h*p], 0]

/-- J a b denotes the supplied derivative in spatial direction b of gradient component a. -/
def spatialDA (J : Fin 3 → Fin 3 → ℝ) (b : Fin 3) : Fields :=
  ![0, ![J 1 b,0,0], ![-J 0 b,0,0], 0]

def staticDA (J : Fin 3 → Fin 3 → ℝ) : Jets :=
  ![0, spatialDA J 0, spatialDA J 1, spatialDA J 2]

def spatialDPhi (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pr qr : Vec) (b : Fin 3) : Fields :=
  ![![J 2 b,0,0], ![0,h*(pr b-p*g b),h*(qr b-q*g b)],
    ![0,-h*(qr b-q*g b),h*(pr b-p*g b)], 0]

def staticDPhi (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) : Jets :=
  ![0, spatialDPhi h p q g J ![pxr,pwr,0] ![pxi,pwi,0] 0,
    spatialDPhi h p q g J ![pxr,pwr,0] ![pxi,pwi,0] 1,
    spatialDPhi h p q g J ![pxr,pwr,0] ![pxi,pwi,0] 2]

def scalarJet (h p q : ℝ) (J : Fin 3 → Fin 3 → ℝ) : ℝ :=
  J 0 0+J 1 1+J 2 2+h^2*(p^2+q^2)

theorem static_kw01 (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) :
    kwRow (staticA g) (staticPhi h p q g) (staticDA J) (staticDPhi h p q g J pxr pxi pwr pwi) 0 1 = 0 := by
  ext k
  fin_cases k <;> simp [kwRow, curvature, exterior, hodge, bracket, staticA, staticPhi,
    staticDA, spatialDA, staticDPhi, spatialDPhi, scalarJet] <;> ring

theorem static_kw02 (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) :
    kwRow (staticA g) (staticPhi h p q g) (staticDA J) (staticDPhi h p q g J pxr pxi pwr pwi) 0 2 = 0 := by
  ext k
  fin_cases k <;> simp [kwRow, curvature, exterior, hodge, bracket, staticA, staticPhi,
    staticDA, spatialDA, staticDPhi, spatialDPhi, scalarJet] <;> ring

theorem static_kw03 (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) :
    kwRow (staticA g) (staticPhi h p q g) (staticDA J) (staticDPhi h p q g J pxr pxi pwr pwi) 0 3 = ![0,-h*(pwr+pxi),-h*(pwi-pxr)] := by
  ext k
  fin_cases k <;> simp [kwRow, curvature, exterior, hodge, bracket, staticA, staticPhi,
    staticDA, spatialDA, staticDPhi, spatialDPhi, scalarJet] <;> ring

theorem static_kw12 (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) :
    kwRow (staticA g) (staticPhi h p q g) (staticDA J) (staticDPhi h p q g J pxr pxi pwr pwi) 1 2 = ![-scalarJet h p q J,0,0] := by
  ext k
  fin_cases k <;> simp [kwRow, curvature, exterior, hodge, bracket, staticA, staticPhi,
    staticDA, spatialDA, staticDPhi, spatialDPhi, scalarJet] <;> ring

theorem static_kw13 (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) :
    kwRow (staticA g) (staticPhi h p q g) (staticDA J) (staticDPhi h p q g J pxr pxi pwr pwi) 1 3 = ![J 2 1-J 1 2,0,0] := by
  ext k
  fin_cases k <;> simp [kwRow, curvature, exterior, hodge, bracket, staticA, staticPhi,
    staticDA, spatialDA, staticDPhi, spatialDPhi, scalarJet] <;> ring

theorem static_kw23 (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) :
    kwRow (staticA g) (staticPhi h p q g) (staticDA J) (staticDPhi h p q g J pxr pxi pwr pwi) 2 3 = ![J 0 2-J 2 0,0,0] := by
  ext k
  fin_cases k <;> simp [kwRow, curvature, exterior, hodge, bracket, staticA, staticPhi,
    staticDA, spatialDA, staticDPhi, spatialDPhi, scalarJet] <;> ring

theorem static_codivergence (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) :
    codivergence (staticA g) (staticPhi h p q g) (staticDPhi h p q g J pxr pxi pwr pwi) =
      ![0,h*(pwi-pxr),-h*(pwr+pxi)] := by
  ext k
  fin_cases k <;> simp [codivergence, bracket, staticA, staticPhi, staticDPhi, spatialDPhi] <;> ring

set_option maxHeartbeats 0 in
/-- Full static jet-shell vanishing, including both orders and diagonal rows.
The hypotheses concern supplied jet numbers, not existence of an underlying U. -/
theorem static_shell (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) (hcr1 : pwr = -pxi) (hcr2 : pwi = pxr)
    (hmx : J 2 0 = J 0 2) (hmw : J 2 1 = J 1 2)
    (hs : scalarJet h p q J = 0) :
    (∀ i j, kwRow (staticA g) (staticPhi h p q g) (staticDA J)
      (staticDPhi h p q g J pxr pxi pwr pwi) i j = 0) ∧
    codivergence (staticA g) (staticPhi h p q g)
      (staticDPhi h p q g J pxr pxi pwr pwi) = 0 := by
  have hj : J 2 2 = -J 0 0-J 1 1-h^2*(p^2+q^2) := by
    unfold scalarJet at hs
    linarith
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
      simp [kwRow, curvature, exterior, hodge, bracket, staticA, staticPhi,
        staticDA, spatialDA, staticDPhi, spatialDPhi, hcr1, hcr2, hmx, hmw, hj] <;> ring
  · rw [static_codivergence]
    ext k
    fin_cases k <;> simp [hcr1, hcr2]

/-- Omitting mixed-partial commutation leaves a nonzero KW row even on the
scalar jet shell. These are the jets of the written pure-slice counterexample
at its axis, but actual derivative realization is not proved in this module. -/
theorem mixed_partial_control :
    let J : Fin 3 → Fin 3 → ℝ := ![![0,0,0], ![0,0,-1], ![0,1,0]]
    scalarJet 1 0 0 J = 0 ∧
    kwRow (staticA 0) (staticPhi 1 0 0 0) (staticDA J)
      (staticDPhi 1 0 0 0 J 0 0 0 0) 1 3 ≠ 0 := by
  dsimp only
  constructor
  · change (0:ℝ)+0+0+1^2*(0^2+0^2)=0
    ring
  · rw [static_kw13]
    intro hz
    have he := congrFun hz 0
    change (1:ℝ)-(-1)=0 at he
    norm_num at he

#print axioms static_kw01
#print axioms static_kw02
#print axioms static_kw03
#print axioms static_kw12
#print axioms static_kw13
#print axioms static_kw23
#print axioms static_codivergence
#print axioms static_shell
#print axioms mixed_partial_control
end KWStaticKWAlgebra
