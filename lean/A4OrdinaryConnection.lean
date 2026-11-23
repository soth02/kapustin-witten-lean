import A4PhaseJet
import BoundaryConclusions

noncomputable section
namespace KWA4OrdinaryConnection
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWSU2Coordinates KWA4PhaseJet KWA4PhaseGauge
open scoped BigOperators

def omegaVector (d : Data) (s : Amplitude) (q : BoundaryPoint) (i : Fin 3) : Vec :=
  ![omega d s q 2 1 i,omega d s q 0 2 i,omega d s q 1 0 i]

def contractedOmega (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (velocity : BoundaryPoint) : Vec := ∑ i : Fin 3, velocity i • omegaVector d s q i

def contractedPhase (d : Data) (q : BoundaryPoint) (velocity : BoundaryPoint) : ℝ :=
  ∑ i : Fin 3, phaseDifferential d q i*velocity i

/-- Literal signs and slot order of the prescribed ordinary connection.
This finite identity is valid even for the totalized formulas; meaningful
boundary interpretation still requires the point to avoid the roots. -/
theorem ordinaryB_rotation (d : Data) (s : Amplitude) (q : BoundaryPoint) (i : Fin 3) :
    ordinaryB d s q i =
      rotation (Pr d (extendPoint q 0)/boundaryModulus d q)
        (Pi d (extendPoint q 0)/boundaryModulus d q) (omegaVector d s q i) -
      phaseDifferential d q i • axis := by
  ext k
  fin_cases k <;>
    simp [ordinaryB,rotation,omegaVector,boundaryT1,boundaryT2,M1,M2,T,axis,
      div_eq_mul_inv] <;> ring

theorem contracted_ordinaryB (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (velocity : BoundaryPoint) :
    (∑ i : Fin 3, velocity i • ordinaryB d s q i) =
      rotation (Pr d (extendPoint q 0)/boundaryModulus d q)
        (Pi d (extendPoint q 0)/boundaryModulus d q) (contractedOmega d s q velocity) -
      contractedPhase d q velocity • axis := by
  simp_rw [ordinaryB_rotation]
  ext k
  fin_cases k <;>
    simp [contractedOmega,contractedPhase,rotation,axis,Fin.sum_univ_three] <;> ring

theorem matrix_sum_real_smul (velocity : BoundaryPoint) (b : Fin 3 → Vec) :
    (∑ i : Fin 3, velocity i • matrix (b i)) = matrix (∑ i : Fin 3, velocity i • b i) := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [matrix,Fin.sum_univ_three] <;> ring

/-- The actual loop connection is precisely the phase rotation of the
contracted frame body rate, minus the phase rate. No parallel lift, PDE,
gauge law or chosen phase branch is assumed in this identity. -/
theorem loopConnection_rotation (d : Data) (s : Amplitude) (γ : OrdinaryLoop d)
    (j : ℕ) (t : ℝ) :
    loopConnection d s γ j t =
      matrix (rotation (Pr d (extendPoint (γ.segment j t) 0)/boundaryModulus d (γ.segment j t))
        (Pi d (extendPoint (γ.segment j t) 0)/boundaryModulus d (γ.segment j t))
        (contractedOmega d s (γ.segment j t)
          (derivWithin (γ.segment j) (Set.Icc (0 : ℝ) 1) t)) -
        contractedPhase d (γ.segment j t)
          (derivWithin (γ.segment j) (Set.Icc (0 : ℝ) 1) t) • axis) := by
  unfold loopConnection
  rw [matrix_sum_real_smul,contracted_ordinaryB]

theorem loopConnection_static (d : Data) (γ : OrdinaryLoop d) (j : ℕ) (t : ℝ) :
    loopConnection d 0 γ j t =
      matrix ((-contractedPhase d (γ.segment j t)
        (derivWithin (γ.segment j) (Set.Icc (0 : ℝ) 1) t)) • axis) := by
  rw [loopConnection_rotation]
  apply congrArg matrix
  ext k
  fin_cases k <;> simp [contractedOmega,omegaVector,omega_zero,rotation,axis,neg_smul]

end KWA4OrdinaryConnection
