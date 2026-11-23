/-
Packet 034, parent lane: slot-level expansion of the fiber pairings and the
separate integrability of every integrand that the principal identity distributes.

Nothing here is new mathematics: it converts the actual Hilbert-fiber inner
products into finite sums of scalar coordinate products, so that `integral_finset_sum`
may be applied with a *separately proved* integrability hypothesis for each term
(the plan forbids real-integral totalization as a substitute).
-/
import PrincipalInterface

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPrincipal034

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Slot-level form of the actual fiber pairings -/

theorem inner_slot_sum (x y : ValueVec) : ⟪x, y⟫_ℝ = ∑ s : Slot, x s * y s := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem norm_sq_slot_sum (x : ValueVec) : ‖x‖ ^ 2 = ∑ s : Slot, x s * x s := by
  rw [← real_inner_self_eq_norm_sq, inner_slot_sum]

/-- `⟪x, formAct M y⟫` as an explicit finite sum of constant-coefficient coordinate products. -/
theorem inner_formAct_slot_sum (M : Fin 8 → Fin 8 → ℝ) (x y : ValueVec) :
    ⟪x, formAct M y⟫_ℝ = ∑ s : Slot, ∑ f : FormSlot,
      M (formIdx (s.1, s.2.1)) (formIdx f) * (x s * y (f.1, f.2, s.2.2)) := by
  rw [inner_slot_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [formAct_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- The same for the composite action `L j k`. -/
theorem inner_L_slot_sum (j k : Fin 3) (x y : ValueVec) :
    ⟪x, L j k y⟫_ℝ = ∑ s : Slot, ∑ f : FormSlot,
      K j (formIdx (s.1, s.2.1)) (formIdx f) * (x s * (formAct (K k) y) (f.1, f.2, s.2.2)) :=
  inner_formAct_slot_sum (K j) x (formAct (K k) y)

/-! ## 2. Continuity of every actual scalar coordinate -/

variable {v : SliceCorrection}

theorem continuous_d_slot (hv : SliceCore v) (r : ℝ) (j : Fin 3) (s : Slot) :
    Continuous (fun u : sphere (0 : E3) 1 => d v r u j s) :=
  continuous_angularDeriv_slotFun hv s r j

theorem continuous_valueOutput_slot (hv : SliceCore v) (r : ℝ) (s : Slot) :
    Continuous (fun u : sphere (0 : E3) 1 => valueOutput v r u s) :=
  continuous_slotFun_polarR hv s r

theorem continuous_formAct_d_slot (hv : SliceCore v) (r : ℝ) (k : Fin 3)
    (M : Fin 8 → Fin 8 → ℝ) (s : Slot) :
    Continuous (fun u : sphere (0 : E3) 1 => (formAct M (d v r u k)) s) := by
  simp only [formAct_apply]
  exact continuous_finset_sum _ fun f _ => (continuous_const.mul (continuous_d_slot hv r k _))

/-! ## 3. Separate integrability of the four integrand shapes -/

theorem integrable_inner_d_L_d (hv : SliceCore v) (r : ℝ) (j k : Fin 3) :
    Integrable (fun u : sphere (0 : E3) 1 => ⟪d v r u j, L j k (d v r u k)⟫_ℝ) σplus := by
  refine integrable_sphere_of_continuous ?_
  simp only [inner_L_slot_sum]
  refine continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun f _ => ?_
  exact continuous_const.mul
    ((continuous_d_slot hv r j s).mul (continuous_formAct_d_slot hv r k (K k) _))

theorem integrable_coord_inner_value_L_d (hv : SliceCore v) (r : ℝ) (j k : Fin 3) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      (u : E3) j * ⟪valueOutput v r u, L j k (d v r u k)⟫_ℝ) σplus := by
  refine integrable_sphere_of_continuous ?_
  refine Continuous.mul ((continuous_apply j).comp continuous_subtype_val) ?_
  simp only [inner_L_slot_sum]
  refine continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun f _ => ?_
  exact continuous_const.mul
    ((continuous_valueOutput_slot hv r s).mul (continuous_formAct_d_slot hv r k (K k) _))

theorem integrable_norm_sq_d (hv : SliceCore v) (r : ℝ) (j : Fin 3) :
    Integrable (fun u : sphere (0 : E3) 1 => ‖d v r u j‖ ^ 2) σplus := by
  refine integrable_sphere_of_continuous ?_
  simp only [norm_sq_slot_sum]
  exact continuous_finset_sum _ fun s _ =>
    (continuous_d_slot hv r j s).mul (continuous_d_slot hv r j s)

theorem integrable_gradsum (hv : SliceCore v) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 => ∑ j : Fin 3, ‖d v r u j‖ ^ 2) σplus :=
  integrable_finset_sum _ fun j _ => integrable_norm_sq_d hv r j

theorem integrable_norm_sq_value (hv : SliceCore v) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 => ‖valueOutput v r u‖ ^ 2) σplus := by
  refine integrable_sphere_of_continuous ?_
  simp only [norm_sq_slot_sum]
  exact continuous_finset_sum _ fun s _ =>
    (continuous_valueOutput_slot hv r s).mul (continuous_valueOutput_slot hv r s)

/-- The off-diagonal sum integrand, exactly as it appears in the expansion of `‖T‖²`. -/
theorem integrable_offdiag_sum (hv : SliceCore v) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ∑ j : Fin 3, ∑ k : Fin 3,
        (if j = k then 0 else ⟪d v r u j, L j k (d v r u k)⟫_ℝ)) σplus := by
  refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => ?_
  by_cases h : j = k
  · simp only [if_pos h]
    exact integrable_zero _ _ _
  · simpa [h] using integrable_inner_d_L_d hv r j k

end KWPrincipal034
