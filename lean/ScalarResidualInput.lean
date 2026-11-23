import OrdinaryBoundaryRates
import OrdinaryScalarBound
import Mathlib.Topology.Order.Compact

/-! Explicit finite scalar jet input for the future residual estimate.
The entries are actual canonical scalar derivatives and the certified
log-reference gradient. No residual, integrability or inverse bound is assumed.
The input is NOT supplied as an axiom and does not modify I0 or the target. -/
noncomputable section
namespace KWTargetScalarResidualInput
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetBoundary
open KWTargetOrdinaryBound KWTargetOrdinaryRates KWTargetOrdinaryTrace
open KWStaticKWReconstruction (gradient)
open KWStaticKWDerivatives (coordDeriv)
open Set

/-- Canonical first derivative errors: x,w,y order. The tangential reference
is the actual logarithmic derivative certified by reference_is_log_derivative. -/
def gradientError (d : Data) (p : Point) : Fin 3 → ℝ :=
  ![gradient (U d) 0 p-referenceTangential d (boundaryPoint p) 0,
    gradient (U d) 1 p-referenceTangential d (boundaryPoint p) 1,
    gradient (U d) 2 p-1/p 3]

/-- Differentiate the actual first derivative error; this is not a free jet. -/
def hessianError (d : Data) (p : Point) (i j : Fin 3) : ℝ :=
  coordDeriv (fun r => gradientError d r i) p j.succ

/-- Uniform thin-collar control through order two, scaled by distance to the
nearest root. Its constants precede every boundary point, height and index.
Regularity is separately explicit in ScalarResidualInput (and in I0). -/
def ThinScalarJets (d : Data) (beta : ℝ) : Prop :=
  ∃ c : ℝ, 0<c ∧ c≤1/4 ∧ ∃ C : ℝ, 0≤C ∧
    ∀ q : BoundaryPoint, ∀ y : ℝ, 0<y → y<c*rootDistance d q →
      |ordinaryRemainder d q y|≤C*(y/rootDistance d q)^beta ∧
      (∀ i : Fin 3, y*|gradientError d (extendPoint q y) i|≤C*(y/rootDistance d q)^beta) ∧
      (∀ i j : Fin 3, y^2*|hessianError d (extendPoint q y) i j|≤C*(y/rootDistance d q)^beta)

/-- Named extra scalar jet input for the intended weighted source estimate,
to be supplied alongside I0 and the geometric/cancellation proofs.
The strict exponent and the finite jets are visible, independent of the
source construction. Existence of this input is not proved in this module. -/
def ScalarResidualInput (d : Data) (epsilon : ℝ) : Prop :=
  ScalarSmooth d ∧ ∃ beta : ℝ, 3/2+epsilon<beta ∧ beta<2 ∧ ThinScalarJets d beta

theorem scaled_gradient_identity (d : Data) (q : BoundaryPoint) (y : ℝ)
    (hy : 0<y) (i : Fin 3) :
    scaledGradientError d q y i=y*gradientError d (extendPoint q y) i := by
  have hq : boundaryPoint (extendPoint q y)=q := by
    ext j
    fin_cases j <;> rfl
  fin_cases i
  · rfl
  · rfl
  · change y*gradient (U d) 2 (extendPoint q y)-1 =
      y*(gradient (U d) 2 (extendPoint q y)-1/y)
    field_simp
    ring

private theorem distance_continuous (d : Data) : Continuous (rootDistance d) := by
  unfold rootDistance planarDistance
  fun_prop

private theorem distance_positive (d : Data) (q : BoundaryPoint)
    (hq : q∈ordinaryBoundary d) : 0<rootDistance d q := by
  change 0<boundaryModulus d q at hq
  rw [modulus_product] at hq
  have h0 : 0≤planarDistance d 0 q := Real.sqrt_nonneg _
  have h1 : 0≤planarDistance d 1 q := Real.sqrt_nonneg _
  apply lt_min <;> nlinarith

private theorem compact_distance_lower (d : Data) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) :
    ∃ delta : ℝ, 0<delta ∧ ∀q∈K, delta≤rootDistance d q := by
  by_cases he : K.Nonempty
  · obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn he (distance_continuous d).continuousOn
    exact ⟨rootDistance d q,distance_positive d q (ho hq),fun r hr => hmin hr⟩
  · exact ⟨1,zero_lt_one,fun q hq => False.elim (he ⟨q,hq⟩)⟩

/-- The stronger finite input really supplies the existing ordinary gradient
interface. No scalar PDE or differentiated boundary limit is used in this
conversion; all compact constants and height thresholds are constructed. -/
theorem thin_jets_imply_compact_gradient (d : Data) (beta : ℝ) (hb : 0≤beta)
    (hj : ThinScalarJets d beta) : CompactScaledGradientBound d beta := by
  obtain ⟨c,hc,_hc1,C,hC,hjets⟩ := hj
  intro K hK ho
  obtain ⟨delta,hdelta,hlower⟩ := compact_distance_lower d K hK ho
  refine ⟨C/delta^beta,div_nonneg hC (Real.rpow_nonneg hdelta.le _),c*delta,mul_pos hc hdelta,?_⟩
  intro q hq y hy hthin i
  have hd : 0<rootDistance d q := distance_positive d q (ho hq)
  have hqd := hlower q hq
  have hratio : y/rootDistance d q≤y/delta := div_le_div_of_nonneg_left hy.le hdelta hqd
  have hpow := Real.rpow_le_rpow (div_pos hy hd).le hratio hb
  have hbound := (hjets q y hy (lt_of_lt_of_le hthin (mul_le_mul_of_nonneg_left hqd hc.le))).2.1 i
  rw [scaled_gradient_identity d q y hy,abs_mul,abs_of_pos hy]
  calc
    y*|gradientError d (extendPoint q y) i| ≤ C*(y/rootDistance d q)^beta := hbound
    _ ≤ C*(y/delta)^beta := mul_le_mul_of_nonneg_left hpow hC
    _ = (C/delta^beta)*y^beta := by rw [Real.div_rpow hy.le hdelta.le]; ring

/-- A residual-strength scalar input also has the ordinary first-gradient
content needed by the earlier O2 consumer. This is an implication between
explicit interfaces, not a construction of either scalar input. -/
theorem residual_input_implies_ordinary (d : Data) (epsilon : ℝ) (he : 0≤epsilon)
    (h : ScalarResidualInput d epsilon) :
    ∃ beta : ℝ, 1<beta ∧ beta<2 ∧ CompactScaledGradientBound d beta := by
  obtain ⟨_hsmooth,beta,hb,hb2,hjets⟩ := h
  exact ⟨beta,by linarith,hb2,thin_jets_imply_compact_gradient d beta (by linarith) hjets⟩

end KWTargetScalarResidualInput
