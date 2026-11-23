/-
Packet 034, parent lane: the principal energy identity `ET = Egrad - W`.

Route (all steps on the actual carriers, only `SliceCore v` and `0 < r` assumed):

* `L j k = formAct (KK j k)` with `KK j k a b = ∑ l, K j a l * K k l b` (accepted `formAct_formAct`);
* `KK k j = - KK j k` off the diagonal (accepted `K_anticomm`), so for each fixed slot pair the
  index weight `cc` is antisymmetric in `(j,k)`;
* every fiber pairing expands into a finite constant-coefficient sum of scalar products, and each
  scalar integral is separately integrable, so `integral_finset_sum` applies;
* the ordered-pair IBP + commutator collapse is the integrated helper-B result
  `KWPrincipal034B.weighted_sum_antisym`, applied once per slot pair.
-/
import PrincipalIBPSum
import PrincipalSplit

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPrincipal034

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection}

/-! ## 1. The composite matrix and its off-diagonal antisymmetry -/

/-- The `8×8` matrix of the composite action `L j k = K_j ∘ K_k`. -/
noncomputable def KK (j k : Fin 3) : Fin 8 → Fin 8 → ℝ := fun a b => ∑ l : Fin 8, K j a l * K k l b

theorem L_eq_formAct_KK (j k : Fin 3) (x : ValueVec) : L j k x = formAct (KK j k) x :=
  formAct_formAct (K j) (K k) x

theorem KK_antisym {j k : Fin 3} (h : j ≠ k) (a b : Fin 8) : KK k j a b = - KK j k a b := by
  have hkj : ¬ (k = j) := fun hc => h hc.symm
  have := K_anticomm k j a b
  rw [if_neg hkj] at this
  simp only [KK]
  linarith

/-- The index weight attached to a fixed slot pair; antisymmetric in `(j,k)` by construction. -/
noncomputable def cc (s : Slot) (f : FormSlot) (j k : Fin 3) : ℝ :=
  if j = k then 0 else KK j k (formIdx (s.1, s.2.1)) (formIdx f)

theorem cc_antisym (s : Slot) (f : FormSlot) (j k : Fin 3) : cc s f k j = - cc s f j k := by
  by_cases h : j = k
  · simp [cc, h]
  · have h' : ¬ (k = j) := fun hc => h hc.symm
    simp only [cc, if_neg h, if_neg h']
    exact KK_antisym h _ _

/-! ## 2. Slot expansion of the two integrated pairings -/

/-- `∫ ⟪d_j, L j k d_k⟫` as a finite constant-coefficient sum of scalar derivative-product
integrals.  Each term is separately integrable (`integrable_deriv_mul_deriv`). -/
theorem integral_inner_d_L_d_expand (hv : SliceCore v) {r : ℝ} (hr : 0 < r) (j k : Fin 3) :
    (∫ u : sphere (0 : E3) 1, ⟪d v r u j, L j k (d v r u k)⟫_ℝ ∂σplus)
      = ∑ s : Slot, ∑ f : FormSlot, KK j k (formIdx (s.1, s.2.1)) (formIdx f)
          * ∫ u : sphere (0 : E3) 1, angularDeriv (slotFun v s) u r j
              * angularDeriv (slotFun v (f.1, f.2, s.2.2)) u r k ∂σplus := by
  have hexp : ∀ u : sphere (0 : E3) 1, ⟪d v r u j, L j k (d v r u k)⟫_ℝ
      = ∑ s : Slot, ∑ f : FormSlot, KK j k (formIdx (s.1, s.2.1)) (formIdx f)
          * (angularDeriv (slotFun v s) u r j
              * angularDeriv (slotFun v (f.1, f.2, s.2.2)) u r k) := by
    intro u
    rw [L_eq_formAct_KK, inner_formAct_slot_sum]
    simp only [d_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finset_sum _ (fun s _ => integrable_finset_sum _ fun f _ =>
        (integrable_deriv_mul_deriv hv s (f.1, f.2, s.2.2) j k hr).const_mul _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finset_sum _ (fun f _ =>
        (integrable_deriv_mul_deriv hv s (f.1, f.2, s.2.2) j k hr).const_mul _)]
  exact Finset.sum_congr rfl fun f _ => integral_const_mul _ _

/-- The same expansion for the coordinate-weighted value pairing. -/
theorem integral_coord_inner_value_L_d_expand (hv : SliceCore v) {r : ℝ} (hr : 0 < r)
    (j k : Fin 3) :
    (∫ u : sphere (0 : E3) 1, (u : E3) j * ⟪valueOutput v r u, L j k (d v r u k)⟫_ℝ ∂σplus)
      = ∑ s : Slot, ∑ f : FormSlot, KK j k (formIdx (s.1, s.2.1)) (formIdx f)
          * ∫ u : sphere (0 : E3) 1, (u : E3) j * slotFun v s (polarR r u)
              * angularDeriv (slotFun v (f.1, f.2, s.2.2)) u r k ∂σplus := by
  have hexp : ∀ u : sphere (0 : E3) 1,
      (u : E3) j * ⟪valueOutput v r u, L j k (d v r u k)⟫_ℝ
      = ∑ s : Slot, ∑ f : FormSlot, KK j k (formIdx (s.1, s.2.1)) (formIdx f)
          * ((u : E3) j * slotFun v s (polarR r u)
              * angularDeriv (slotFun v (f.1, f.2, s.2.2)) u r k) := by
    intro u
    rw [L_eq_formAct_KK, inner_formAct_slot_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by
      simp only [d_apply, valueOutput_apply']; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp)]
  rw [integral_finset_sum _ (fun s _ => integrable_finset_sum _ fun f _ =>
        (integrable_coord_mul_deriv hv s (f.1, f.2, s.2.2) j k hr).const_mul _)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finset_sum _ (fun f _ =>
        (integrable_coord_mul_deriv hv s (f.1, f.2, s.2.2) j k hr).const_mul _)]
  exact Finset.sum_congr rfl fun f _ => integral_const_mul _ _

/-! ## 3. The off-diagonal collapse -/

/-- Exchange the two outer finite index sums with the two inner slot sums. -/
theorem sum_exchange4 (g : Fin 3 → Fin 3 → Slot → FormSlot → ℝ) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ s : Slot, ∑ f : FormSlot, g j k s f)
      = ∑ s : Slot, ∑ f : FormSlot, ∑ j : Fin 3, ∑ k : Fin 3, g j k s f := by
  calc (∑ j : Fin 3, ∑ k : Fin 3, ∑ s : Slot, ∑ f : FormSlot, g j k s f)
      = ∑ j : Fin 3, ∑ s : Slot, ∑ k : Fin 3, ∑ f : FormSlot, g j k s f :=
        Finset.sum_congr rfl fun j _ => by rw [Finset.sum_comm]
    _ = ∑ s : Slot, ∑ j : Fin 3, ∑ k : Fin 3, ∑ f : FormSlot, g j k s f := by
        rw [Finset.sum_comm]
    _ = ∑ s : Slot, ∑ j : Fin 3, ∑ f : FormSlot, ∑ k : Fin 3, g j k s f :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => by rw [Finset.sum_comm]
    _ = ∑ s : Slot, ∑ f : FormSlot, ∑ j : Fin 3, ∑ k : Fin 3, g j k s f :=
        Finset.sum_congr rfl fun s _ => by rw [Finset.sum_comm]

/-- The integrated off-diagonal remainder of `‖T‖²` is exactly `W`. -/
theorem offdiag_integral_eq_W (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    (∑ j : Fin 3, ∑ k : Fin 3,
      if j = k then 0
      else ∫ u : sphere (0 : E3) 1, ⟪d v r u j, L j k (d v r u k)⟫_ℝ ∂σplus) = W v r := by
  have hL : ∀ j k : Fin 3,
      (if j = k then (0 : ℝ)
        else ∫ u : sphere (0 : E3) 1, ⟪d v r u j, L j k (d v r u k)⟫_ℝ ∂σplus)
      = ∑ s : Slot, ∑ f : FormSlot, cc s f j k
          * ∫ u : sphere (0 : E3) 1, angularDeriv (slotFun v s) u r j
              * angularDeriv (slotFun v (f.1, f.2, s.2.2)) u r k ∂σplus := by
    intro j k
    by_cases h : j = k
    · simp [cc, h]
    · simp only [if_neg h, cc, if_neg h]
      exact integral_inner_d_L_d_expand hv hr j k
  have hR : ∀ j k : Fin 3,
      (if j = k then (0 : ℝ)
        else ∫ u : sphere (0 : E3) 1,
          (u : E3) j * ⟪valueOutput v r u, L j k (d v r u k)⟫_ℝ ∂σplus)
      = ∑ s : Slot, ∑ f : FormSlot, cc s f j k
          * ∫ u : sphere (0 : E3) 1, (u : E3) j * slotFun v s (polarR r u)
              * angularDeriv (slotFun v (f.1, f.2, s.2.2)) u r k ∂σplus := by
    intro j k
    by_cases h : j = k
    · simp [cc, h]
    · simp only [if_neg h, cc, if_neg h]
      exact integral_coord_inner_value_L_d_expand hv hr j k
  simp only [W, hL, hR]
  -- exchange (j,k) with (s,f) on both sides, then apply the antisymmetric-weight collapse
  rw [sum_exchange4 (fun j k s f => cc s f j k
        * ∫ u : sphere (0 : E3) 1, angularDeriv (slotFun v s) u r j
            * angularDeriv (slotFun v (f.1, f.2, s.2.2)) u r k ∂σplus),
      sum_exchange4 (fun j k s f => cc s f j k
        * ∫ u : sphere (0 : E3) 1, (u : E3) j * slotFun v s (polarR r u)
            * angularDeriv (slotFun v (f.1, f.2, s.2.2)) u r k ∂σplus)]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun f _ =>
    weighted_sum_antisym hv hr s (f.1, f.2, s.2.2) (cc s f) (cc_antisym s f)

end KWPrincipal034
