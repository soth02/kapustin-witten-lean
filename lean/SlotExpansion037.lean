/-
Packet 037, lane A: the pointwise slot expansion `hexpand`.

`KWSingular036Q.singular_energy_identity_of_pointwise` reduces the singular energy identity to two
pointwise finite-dimensional linear-algebra premises.  This file discharges the first of them.

The content is a single generic fact: for ANY additive, ℝ-homogeneous fiber map `F : ValueVec →
ValueVec`, the pairing `⟪y, F x⟫` is the double slot sum of the matrix `⟪e_s, F e_t⟫` against
`y s * x t`.  Instantiating `F := formAct (K j) ∘ M n` and feeding in the accepted affineness
`KWSingular036B.kappa_affine` of that matrix gives `hexpand` verbatim; the two slot bridges
`KWSingular035.d_slot` and `KWSingular035.valueOutput_slot` are definitional.
-/
import ContractionPremises036

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSlot037A

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The slot basis of the fiber space -/

/-- Every fiber vector is its own slot expansion in the basis `eSlot`. -/
theorem slot_basis (x : ValueVec) : x = ∑ t : Slot, x t • KWSingular036B.eSlot t := by
  classical
  ext s
  rw [KWAngularOperator.sum_apply_slot]
  have hterm : ∀ t : Slot, (x t • KWSingular036B.eSlot t) s = if s = t then x t else 0 := by
    intro t
    simp only [PiLp.smul_apply, KWSingular036B.eSlot, EuclideanSpace.single_apply, smul_eq_mul]
    by_cases h : s = t
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  simp

/-- Pairing against a slot basis vector reads off that slot. -/
theorem inner_eSlot_left (s : Slot) (w : ValueVec) :
    ⟪KWSingular036B.eSlot s, w⟫_ℝ = w s := by
  classical
  rw [KWPrincipal034.inner_slot_sum]
  simp [KWSingular036B.eSlot, EuclideanSpace.single_apply]

/-! ## 2. Additive, homogeneous fiber maps commute with finite sums -/

/-- An ℝ-homogeneous fiber map kills the zero vector. -/
theorem map_zero_of_smul (F : ValueVec → ValueVec)
    (hsmul : ∀ (c : ℝ) (a : ValueVec), F (c • a) = c • F a) : F 0 = 0 := by
  have h := hsmul 0 0
  rwa [zero_smul, zero_smul] at h

/-- An additive, homogeneous fiber map commutes with finite sums. -/
theorem map_finset_sum (F : ValueVec → ValueVec)
    (hadd : ∀ a b : ValueVec, F (a + b) = F a + F b)
    (hsmul : ∀ (c : ℝ) (a : ValueVec), F (c • a) = c • F a)
    (S : Finset Slot) (g : Slot → ValueVec) :
    F (∑ t ∈ S, g t) = ∑ t ∈ S, F (g t) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty]
    exact map_zero_of_smul F hsmul
  · intro a S' ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

/-! ## 3. The generic slot-matrix expansion of a fiber pairing -/

/-- **Slot-matrix expansion of a linear fiber pairing.**  For any additive, ℝ-homogeneous
`F : ValueVec → ValueVec`, the pairing `⟪y, F x⟫` is the double slot sum of the constant matrix
`⟪e_s, F e_t⟫` against the coordinate products `y s * x t`. -/
theorem linear_pairing_expand (F : ValueVec → ValueVec)
    (hadd : ∀ a b : ValueVec, F (a + b) = F a + F b)
    (hsmul : ∀ (c : ℝ) (a : ValueVec), F (c • a) = c • F a)
    (y x : ValueVec) :
    ⟪y, F x⟫_ℝ = ∑ s : Slot, ∑ t : Slot,
      ⟪KWSingular036B.eSlot s, F (KWSingular036B.eSlot t)⟫_ℝ * (y s * x t) := by
  classical
  have hFx : F x = ∑ t : Slot, x t • F (KWSingular036B.eSlot t) := by
    conv_lhs => rw [slot_basis x]
    rw [map_finset_sum F hadd hsmul]
    exact Finset.sum_congr rfl (fun t _ => hsmul (x t) (KWSingular036B.eSlot t))
  rw [KWPrincipal034.inner_slot_sum, hFx]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [KWAngularOperator.sum_apply_slot, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [inner_eSlot_left, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ## 4. The pointwise slot expansion `hexpand` -/

/-- The singular potential block is additive in the fiber argument. -/
theorem M_add (n : E3) (a b : ValueVec) : M n (a + b) = M n a + M n b := by
  simp only [KWSingular035.M_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [KWPotentialSymmetry.lieAct_add_right, KWPotentialSymmetry.formAct_add]

/-- The singular potential block is ℝ-homogeneous in the fiber argument. -/
theorem M_smul (n : E3) (c : ℝ) (a : ValueVec) : M n (c • a) = c • M n a := by
  simp only [KWSingular035.M_def]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [KWPotentialSymmetry.lieAct_smul_right, KWPotentialSymmetry.formAct_smul]

/-- **The pointwise slot expansion.**  This is literally the `hexpand` premise of
`KWSingular036Q.singular_energy_identity_of_pointwise`. -/
theorem slot_expansion {v : SliceCorrection} {r : ℝ} :
    ∀ (u : sphere (0 : E3) 1) (j : Fin 3),
      ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
        = ∑ s : Slot, ∑ t : Slot, KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)) := by
  classical
  intro u j
  have hadd : ∀ a b : ValueVec,
      formAct (K j) (M ((u : E3)) (a + b))
        = formAct (K j) (M ((u : E3)) a) + formAct (K j) (M ((u : E3)) b) := by
    intro a b
    rw [M_add, KWPotentialSymmetry.formAct_add]
  have hsmul : ∀ (c : ℝ) (a : ValueVec),
      formAct (K j) (M ((u : E3)) (c • a)) = c • formAct (K j) (M ((u : E3)) a) := by
    intro c a
    rw [M_smul, KWPotentialSymmetry.formAct_smul]
  rw [linear_pairing_expand (fun x => formAct (K j) (M ((u : E3)) x)) hadd hsmul
    (d v r u j) (valueOutput v r u)]
  simp only [KWSingular036B.kappa_affine, KWSingular035.d_slot, KWSingular035.valueOutput_slot]

/-- **Consumer bridge (scope check).**  `slot_expansion` is accepted verbatim as the `hexpand`
premise of `KWSingular036Q.singular_energy_identity_of_pointwise`; only `hassemble` (lane B)
remains. -/
example {v : SliceCorrection} {r : ℝ} (hv : SliceCore v) (hr : 0 < r)
    (hassemble : ∀ u : sphere (0 : E3) 1,
      (∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
        -((KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
            + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
                - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
          * (slotFun v s (polarR r u) * slotFun v t (polarR r u))))
        = ⟪ valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)
          - ⟪ valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2) :
    ES v r = ET v r + EM v r + EC v r :=
  KWSingular036Q.singular_energy_identity_of_pointwise hv hr slot_expansion hassemble

#print axioms slot_basis
#print axioms inner_eSlot_left
#print axioms map_zero_of_smul
#print axioms map_finset_sum
#print axioms M_add
#print axioms M_smul
#print axioms linear_pairing_expand
#print axioms slot_expansion

end KWSlot037A
