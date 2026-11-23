/-
Packet 037, parent integration: the actual singular-energy identity.

Review 036 reduced the frozen target to exactly two POINTWISE slot identities, `hexpand` and
`hassemble`, in `KWSingular036Q.singular_energy_identity_of_pointwise`.  This module discharges
both and applies that accepted capstone, so the final statement carries only `SliceCore v` and
`0 < r`.

Lane A (`SlotExpansion037`) supplies the finite pairing expansion of a linear fiber map and the
raw slot expansion `hexpand`.  Lane B (`CoefficientReassembly037`) supplies the differentiated
slot-matrix coefficient identity and the totalized real recombination (valid at height `0`).
This file owns only the interface wiring: linearity of the actual composites `K_j ∘ M n` and
`K_j ∘ dM_j n`, the two slot-sum-to-inner-product bridges, and `hassemble`.
-/
import SlotExpansion037
import CoefficientReassembly037

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular037

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Linearity of the actual fiber composites -/

/-- Lane A already supplies fiber linearity of `M n`; it is reused, not duplicated. -/
theorem M_add (n : E3) (x y : ValueVec) : M n (x + y) = M n x + M n y := KWSlot037A.M_add n x y

theorem M_smul (n : E3) (c : ℝ) (x : ValueVec) : M n (c • x) = c • M n x := KWSlot037A.M_smul n c x

theorem M0_add (x y : ValueVec) : M0 (x + y) = M0 x + M0 y := by
  simp only [KWSingular035.M0, KWPotentialSymmetry.lieAct_add_right,
    KWPotentialSymmetry.formAct_add]
  abel

theorem M0_smul (c : ℝ) (x : ValueVec) : M0 (c • x) = c • M0 x := by
  simp only [KWSingular035.M0, KWPotentialSymmetry.lieAct_smul_right,
    KWPotentialSymmetry.formAct_smul, smul_add]

theorem M1_add (x y : ValueVec) : M1 (x + y) = M1 x + M1 y := by
  simp only [KWSingular035.M1, KWPotentialSymmetry.lieAct_add_right,
    KWPotentialSymmetry.formAct_add]
  abel

theorem M1_smul (c : ℝ) (x : ValueVec) : M1 (c • x) = c • M1 x := by
  simp only [KWSingular035.M1, KWPotentialSymmetry.lieAct_smul_right,
    KWPotentialSymmetry.formAct_smul, smul_add]

theorem dM_add (j : Fin 3) (n : E3) (x y : ValueVec) :
    dM j n (x + y) = dM j n x + dM j n y := by
  simp only [KWSingular035.dM, M0_add, M1_add, smul_add]
  abel

theorem dM_smul (j : Fin 3) (n : E3) (c : ℝ) (x : ValueVec) :
    dM j n (c • x) = c • dM j n x := by
  simp only [KWSingular035.dM, M0_smul, M1_smul, smul_add, smul_smul, mul_comm]

theorem KM_add (j : Fin 3) (n : E3) (x y : ValueVec) :
    formAct (K j) (M n (x + y)) = formAct (K j) (M n x) + formAct (K j) (M n y) := by
  rw [M_add, KWPotentialSymmetry.formAct_add]

theorem KM_smul (j : Fin 3) (n : E3) (c : ℝ) (x : ValueVec) :
    formAct (K j) (M n (c • x)) = c • formAct (K j) (M n x) := by
  rw [M_smul, KWPotentialSymmetry.formAct_smul]

theorem KdM_add (j : Fin 3) (n : E3) (x y : ValueVec) :
    formAct (K j) (dM j n (x + y)) = formAct (K j) (dM j n x) + formAct (K j) (dM j n y) := by
  rw [dM_add, KWPotentialSymmetry.formAct_add]

theorem KdM_smul (j : Fin 3) (n : E3) (c : ℝ) (x : ValueVec) :
    formAct (K j) (dM j n (c • x)) = c • formAct (K j) (dM j n x) := by
  rw [dM_smul, KWPotentialSymmetry.formAct_smul]

/-! ## 2. Slot sums to fiber inner products -/

theorem sum_cc_eq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (j : Fin 3) :
    (∑ s : Slot, ∑ t : Slot, KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
        * (slotFun v s (polarR r u) * slotFun v t (polarR r u)))
      = ⟪valueOutput v r u, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ := by
  rw [KWSlot037A.linear_pairing_expand (fun z => formAct (K j) (M ((u : E3)) z))
      (KM_add j ((u : E3))) (fun c z => KM_smul j ((u : E3)) c z)
      (valueOutput v r u) (valueOutput v r u)]
  simp only [KWSingular036B.kappa_affine, KWSingular035.valueOutput_slot]

theorem sum_Dcc_eq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) (j : Fin 3) :
    (∑ s : Slot, ∑ t : Slot, KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u
        * (slotFun v s (polarR r u) * slotFun v t (polarR r u)))
      = ⟪valueOutput v r u, formAct (K j) (dM j ((u : E3)) (valueOutput v r u))⟫_ℝ := by
  rw [KWSlot037A.linear_pairing_expand (fun z => formAct (K j) (dM j ((u : E3)) z))
      (KdM_add j ((u : E3))) (fun c z => KdM_smul j ((u : E3)) c z)
      (valueOutput v r u) (valueOutput v r u)]
  simp only [KWSlot037B.dkappa_affine, KWSingular035.valueOutput_slot]

theorem inner_gamma (n : E3) (x y : ValueVec) :
    ⟪x, gammaFiber n y⟫_ℝ = ∑ j : Fin 3, n j * ⟪x, formAct (K j) y⟫_ℝ := by
  simp only [KWAngularOperator.gammaFiber, inner_sum, real_inner_smul_right]

/-! ## 3. `hassemble` -/

/-- **The pointwise reassembly identity**, on the WHOLE sphere.  At height `0` both sides are
literally `0` (Lean division by zero), so no positivity or hemisphere restriction is used. -/
theorem assemble_pointwise (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    (∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
      -((KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
            * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
        * (slotFun v s (polarR r u) * slotFun v t (polarR r u))))
      = ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)
        - ⟪valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
            / ((u : E3) 2) ^ 2 := by
  have key : ∀ j : Fin 3,
      (∑ s : Slot, ∑ t : Slot,
        -((KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
            + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
                - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
          * (slotFun v s (polarR r u) * slotFun v t (polarR r u))))
        = -((⟪valueOutput v r u, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
                * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
              + ((u : E3) j * ⟪valueOutput v r u,
                    formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
                  - ⟪valueOutput v r u,
                      formAct (K j) (dM j ((u : E3)) (valueOutput v r u))⟫_ℝ) / (u : E3) 2)) := by
    intro j
    have hstep : ∀ s t : Slot,
        -((KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
            + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
                - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
          * (slotFun v s (polarR r u) * slotFun v t (polarR r u)))
          = (-((if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
                + (u : E3) j / (u : E3) 2))
              * (KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
                  * (slotFun v s (polarR r u) * slotFun v t (polarR r u)))
            + (1 / (u : E3) 2)
              * (KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u
                  * (slotFun v s (polarR r u) * slotFun v t (polarR r u))) := by
      intro s t; ring
    simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, sum_cc_eq, sum_Dcc_eq]
    ring
  rw [Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => key j]
  have halg := KWSlot037B.assemble_algebra ((u : E3) 2) (fun j : Fin 3 => (u : E3) j)
    (fun j : Fin 3 => ⟪valueOutput v r u,
      formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ)
    (fun j : Fin 3 => ⟪valueOutput v r u,
      formAct (K j) (dM j ((u : E3)) (valueOutput v r u))⟫_ℝ) rfl
  simp only [] at halg
  rw [halg]
  have hC : ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ
      = (∑ j : Fin 3, ⟪valueOutput v r u,
            formAct (K j) (dM j ((u : E3)) (valueOutput v r u))⟫_ℝ)
        - 2 * (∑ j : Fin 3, (u : E3) j * ⟪valueOutput v r u,
            formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ) := by
    rw [KWSingular035.C_def, inner_sub_right, inner_sum, real_inner_smul_right, inner_gamma]
  have hA : ⟪valueOutput v r u,
        A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
      = ⟪valueOutput v r u, formAct (K 2) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
        - (u : E3) 2 * (∑ j : Fin 3, (u : E3) j * ⟪valueOutput v r u,
            formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ) := by
    rw [KWSingular035.A_def, inner_sub_right, real_inner_smul_right, inner_gamma]
  rw [hC, hA]

/-! ## 4. The capstone -/

/-- **The actual singular-energy identity.**  Only `SliceCore v` and `0 < r` survive. -/
theorem singular_energy_identity {v : SliceCorrection} {r : ℝ}
    (hv : SliceCore v) (hr : 0 < r) :
    KWSingular035.ES v r = KWPrincipal034.ET v r
      + KWSingular035.EM v r + KWSingular035.EC v r :=
  KWSingular036Q.singular_energy_identity_of_pointwise hv hr
    KWSlot037A.slot_expansion (assemble_pointwise v r)

#print axioms sum_cc_eq
#print axioms sum_Dcc_eq
#print axioms assemble_pointwise
#print axioms singular_energy_identity

end KWSingular037
