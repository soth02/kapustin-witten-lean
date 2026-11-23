import OrdinaryLeadingBridge
import ScalarResidualInput

/-! Exact field decomposition of the actual ordinary collar. This is a value
identity, not a differentiation or a residual-bound theorem. -/
set_option maxHeartbeats 0
noncomputable section
namespace KWOrdinaryCollarDecomposition
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryLeading KWTargetOrdinaryTrace KWTargetOrdinaryBound
open KWTargetScalarResidualInput KWStaticKWReconstruction

def leadingConnection (d : Data) (s : Amplitude) (q : BoundaryPoint) :
    KWStaticKWAlgebra.Fields := ![ordinaryB d s q 0,ordinaryB d s q 1,ordinaryB d s q 2,0]

def perpendicularSpin (d : Data) (s : Amplitude) (q : BoundaryPoint) :
    KWStaticKWAlgebra.Fields := fun i =>
  extendCovector (omega d s q 1 0) i • boundaryT2 d q+
  extendCovector (omega d s q 0 2) i • boundaryT1 d q

def scalarConnectionError (d : Data) (q : BoundaryPoint) (y : ℝ) :
    KWStaticKWAlgebra.Fields :=
  ![0,gradientError d (extendPoint q y) 1 • T,
    (-gradientError d (extendPoint q y) 0) • T,0]

theorem connection_decomposition (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (y : ℝ) (hy : 0<y) (hq : q∈ordinaryBoundary d) :
    (collar d s).1 (extendPoint q y) = leadingConnection d s q+
      scalarConnectionError d q y+
      (boundaryModulus d q/distanceProduct d (extendPoint q y)-1) •
        perpendicularSpin d s q := by
  have hb : boundaryModulus d q≠0 := ne_of_gt hq
  have hD : distanceProduct d (extendPoint q y)≠0 := by
    apply ne_of_gt
    unfold distanceProduct distance extendPoint
    positivity
  have hphase (i : Fin 3) : (-phaseDifferential d q i) • T =
      embed (referenceTangential d q) i := by
    have h := congrFun (reference_connection d q) i
    simpa [ordinaryB_zero] using h
  have hq' : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  have hpr : Pr d (extendPoint q y)=Pr d (extendPoint q 0) := rfl
  have hpi : Pi d (extendPoint q y)=Pi d (extendPoint q 0) := rfl
  have hheight : extendPoint q y 3=y := rfl
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [collar,leadingConnection,scalarConnectionError,perpendicularSpin,
      ordinaryB,gradientError,boundaryT1,boundaryT2,M1,M2,T,extendCovector,hq',
      staticBackground,connection,KWStaticKWDerivatives.reconstructedA,
      KWStaticKWAlgebra.staticA,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hpr,hpi,hheight]
  all_goals
    have hp0 := congrFun (hphase 0) 0
    have hp1 := congrFun (hphase 1) 0
    have hp2 := congrFun (hphase 2) 0
    simp [embed,T] at hp0 hp1 hp2
    simp only [←hp0,←hp1,←hp2] <;> (try field_simp [hb,hD]) <;> ring

/-- The nonlinear exponential factor and normal derivative error remain
literal scalar quantities; no limiting field identification is assumed. -/
theorem higgs_decomposition (d : Data) (s : Amplitude) (q : BoundaryPoint)
    (y : ℝ) (hy : 0<y) (hq : q∈ordinaryBoundary d) :
    (collar d s).2 (extendPoint q y) =
      (y⁻¹) • ordinaryTau d s q+
      (fun i => (gradientError d (extendPoint q y) 2 *
        extendCovector (theta d s q 0) i) • T)+
      ((Real.exp (-ordinaryRemainder d q y)-1)/y) •
        (fun i => extendCovector (theta d s q 1) i • boundaryT1 d q+
          extendCovector (theta d s q 2) i • boundaryT2 d q) := by
  have hb : boundaryModulus d q≠0 := ne_of_gt hq
  have he := normalized_exponential_identity d q y hy hq
  change y*boundaryModulus d q*Real.exp (-U d (extendPoint q y)) =
    Real.exp (-ordinaryRemainder d q y) at he
  rw [←he]
  have hq' : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  have hpr : Pr d (extendPoint q y)=Pr d (extendPoint q 0) := rfl
  have hpi : Pi d (extendPoint q y)=Pi d (extendPoint q 0) := rfl
  have hheight : extendPoint q y 3=y := rfl
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [collar,ordinaryTau,gradientError,boundaryT1,boundaryT2,M1,M2,T,
      extendCovector,hq',Pi.add_apply,Pi.smul_apply,smul_eq_mul,hpr,hpi,hheight]
  all_goals field_simp [hb,hy.ne'] <;> ring

end KWOrdinaryCollarDecomposition
