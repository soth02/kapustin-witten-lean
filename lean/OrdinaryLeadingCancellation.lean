import FermiResidualAlgebra

/-! Finite leading ordinary-pole cancellation. Every frame structure,
divergence and Higgs derivative entry is defined from the same skew
connection and phase data. Curvature is deliberately retained; identifying
these entries with an actual frame's derivatives is a separate obligation. -/
noncomputable section
namespace KWOrdinaryLeadingCancellation
open KWStaticKWAlgebra KWTargetFermiResidual

def extendSpin (k : Fin 3 → Vec) : Fields := ![k 0,k 1,k 2,0]
def extendPhase (xi : Vec) : Fin 4 → ℝ := ![xi 0,xi 1,xi 2,0]

def omega (k : Fin 3 → Vec) (a b i : Fin 4) : ℝ :=
  let z := extendSpin k i
  (![![0,-z 2,z 1,0],![z 2,0,-z 0,0],![-z 1,z 0,0,0],![0,0,0,0]] : Fin 4 → Fin 4 → ℝ) a b

def frameStructure (k : Fin 3 → Vec) : Structure :=
  fun i j a => omega k a j i-omega k a i j

def divergences (k : Fin 3 → Vec) : Fin 4 → ℝ :=
  fun i => ∑ j : Fin 4, omega k j i j

def triple (c s : ℝ) : Fields := ![T,![0,c,s],![0,-s,c],0]

def leadingA (k : Fin 3 → Vec) (xi : Vec) (c s : ℝ) : Fields :=
  fun i => (extendSpin k i 0-extendPhase xi i) • T+
    extendSpin k i 1 • triple c s 1+extendSpin k i 2 • triple c s 2

def leadingPhi (c s y : ℝ) : Fields := fun i => y⁻¹ • triple c s i

/-- Tangential derivatives are the phase derivatives. The normal derivative
is the actual derivative of 1/y; normal phase and frame data are zero. -/
def leadingDPhi (xi : Vec) (c s y : ℝ) : Jets :=
  fun i j => (extendPhase xi i/y) • bracket T (triple c s j)-
    (if i=3 then y⁻¹^2 else 0) • triple c s j

set_option maxHeartbeats 0 in
/-- All negative-power Higgs contributions cancel. The unrestricted dA is
retained on both sides, so no flatness or zero curvature has been assumed. -/
theorem leading_poles_cancel (k : Fin 3 → Vec) (xi : Vec) (c s y : ℝ)
    (hc : c^2+s^2=1) (_hy : y≠0) (dA : Jets) :
    frameSource (frameStructure k) (divergences k) (leadingA k xi c s)
      (leadingPhi c s y) dA (leadingDPhi xi c s y) =
    frameSource (frameStructure k) (divergences k) (leadingA k xi c s) 0 dA 0 := by
  have hs : s^2=1-c^2 := by linarith
  ext row a
  fin_cases row <;> fin_cases a
  all_goals
    simp [frameSource,frameKWRow,frameExterior,frameCodivergence,
      KWStaticKWAlgebra.exterior,codivergence,hodge,bracket,
      leadingA,leadingPhi,leadingDPhi,triple,T,frameStructure,divergences,omega,
      extendSpin,extendPhase,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,
      div_eq_mul_inv,inv_pow] <;> ring_nf <;> (try simp only [hs]) <;> ring

end KWOrdinaryLeadingCancellation