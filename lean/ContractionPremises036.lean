/-
Packet 036, parent integration: discharging the premises of the lane-B contraction.

`KWSingular036B.singular_cross_ibp_of_expansion` reduces the operator seam `hIBP` to seven named
premises.  Five of them are settled here for every actual core field and positive radius:

  `hpair` from lane A's unconditional weighted scalar pairing (with `w := v`, `s := r`);
  `hIL`   from lane A's `integrable_I2 + integrable_I3`;
  `hIR`, `hIC` from the parent collar-clipping lemma;
  `hIA`   from the parent `integrable_inner_A_M`.

What is left is exactly the two POINTWISE slot-expansion identities `hexpand` and `hassemble`.
They contain no analysis at all — no integral, no measure, no limit — only the finite linear algebra
of writing `formAct (K j) ∘ M n`, `formAct (K j) ∘ dM j n`, `Γ(n) ∘ M n` and `A n ∘ M n` in the slot
basis.  That is the honest residue of this packet.
-/
import SingularContraction036
import SingularEnergy036

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular036Q

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection} {r : ℝ}

theorem continuous_cc (c0 cX cY : ℝ) :
    Continuous fun u : sphere (0 : E3) 1 => KWSingular035A2.cc c0 cX cY u := by
  simp only [KWSingular035A2.cc]
  exact (continuous_const.add (continuous_const.mul (continuous_coord 0))).add
    (continuous_const.mul (continuous_coord 1))

theorem continuous_Dcc (c0 cX cY : ℝ) (j : Fin 3) :
    Continuous fun u : sphere (0 : E3) 1 => KWSingular035A2.Dcc c0 cX cY j u := by
  simp only [KWSingular035A2.Dcc]
  exact (continuous_const.mul (continuous_const.sub
      ((continuous_coord j).mul (continuous_coord 0)))).add
    (continuous_const.mul (continuous_const.sub ((continuous_coord j).mul (continuous_coord 1))))

/-! ## `hpair` — lane A, specialised to one core and one radius -/

theorem pair_premise (hv : SliceCore v) (hr : 0 < r) :
    ∀ (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3),
      (∫ u : sphere (0 : E3) 1, KWSingular035A2.cc c0 cX cY u / (u : E3) 2
          * (angularDeriv (slotFun v a) u r j * slotFun v b (polarR r u)
            + slotFun v a (polarR r u) * angularDeriv (slotFun v b) u r j) ∂σplus)
        = ∫ u : sphere (0 : E3) 1,
            (KWSingular035A2.cc c0 cX cY u * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
              + ((u : E3) j * KWSingular035A2.cc c0 cX cY u
                  - KWSingular035A2.Dcc c0 cX cY j u) / (u : E3) 2)
            * (slotFun v a (polarR r u) * slotFun v b (polarR r u)) ∂σplus :=
  fun c0 cX cY a b j =>
    KWSingular036A2.weighted_scalar_tangential_ibp_core hv hv c0 cX cY a b j hr hr

/-! ## `hIL` — lane A's two derivative integrands, added -/

theorem IL_premise (hv : SliceCore v) (hr : 0 < r) :
    ∀ (j : Fin 3) (s t : Slot), Integrable (fun u : sphere (0 : E3) 1 =>
      KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u / (u : E3) 2
        * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
          + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)) σplus := by
  intro j s t
  have h2 := KWSingular036A.integrable_I2 hv hv (kapC j s t) (kap0 j s t) (kap1 j s t) s t j hr hr
  have h3 := KWSingular036A.integrable_I3 hv hv (kapC j s t) (kap0 j s t) (kap1 j s t) s t j hr hr
  refine (h2.add h3).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply]
  ring

/-! ## `hIR` — the right-hand weight, integrable by collar clipping -/

theorem IR_premise (hv : SliceCore v) (hr : 0 < r) :
    ∀ (j : Fin 3) (s t : Slot), Integrable (fun u : sphere (0 : E3) 1 =>
      (KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
            * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
        * (slotFun v s (polarR r u) * slotFun v t (polarR r u))) σplus := by
  intro j s t
  set c0 := kapC j s t; set cX := kap0 j s t; set cY := kap1 j s t
  have hclipped := integrable_div_height_pow hv hr 2
    (fun u : sphere (0 : E3) 1 =>
      (KWSingular035A2.cc c0 cX cY u * (if (2 : Fin 3) = j then (1:ℝ) else 0)
        + ((u : E3) j * KWSingular035A2.cc c0 cX cY u
            - KWSingular035A2.Dcc c0 cX cY j u) * (u : E3) 2)
      * (slotFun v s (polarR r u) * slotFun v t (polarR r u)))
    ((((continuous_cc c0 cX cY).mul continuous_const).add
        ((((continuous_coord j).mul (continuous_cc c0 cX cY)).sub
          (continuous_Dcc c0 cX cY j)).mul (continuous_coord 2))).mul
      ((continuous_slotFun_polarR hv s r).mul (continuous_slotFun_polarR hv t r)))
    (by intro u hval _; simp only [hval s, zero_mul, mul_zero])
  refine hclipped.congr ?_
  filter_upwards [KWSingular035W.ae_height_ne_zero] with u hu
  by_cases hj : (2 : Fin 3) = j
  · simp only [if_pos hj]; field_simp; ring
  · simp only [if_neg hj]; field_simp; ring

/-! ## `hIC` and `hIA` — the two assembled energy integrands -/

theorem IC_premise (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)) σplus := by
  have hM : ∀ s : Slot, Continuous fun u : sphere (0 : E3) 1 =>
      M ((u : E3)) (valueOutput v r u) s := fun s => continuous_M_slot (continuous_value_slot hv r) s
  have hdM : ∀ (j : Fin 3) (s : Slot), Continuous fun u : sphere (0 : E3) 1 =>
      dM j ((u : E3)) (valueOutput v r u) s := by
    intro j s
    simp only [dM, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ((continuous_const.sub ((continuous_coord j).mul (continuous_coord 0))).mul
        (continuous_M0_slot (continuous_value_slot hv r) s)).add
      ((continuous_const.sub ((continuous_coord j).mul (continuous_coord 1))).mul
        (continuous_M1_slot (continuous_value_slot hv r) s))
  have hzero : ∀ u : sphere (0 : E3) 1, (∀ s : Slot, slotFun v s (polarR r u) = 0) →
      (∀ (s : Slot) (j : Fin 3), angularDeriv (slotFun v s) u r j = 0) →
      ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ = 0 := by
    intro u hval _
    rw [inner_slot_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show valueOutput v r u s = slotFun v s (polarR r u) from rfl, hval s, zero_mul]
  have hcont : Continuous fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ := by
    have hexp : ∀ u : sphere (0 : E3) 1,
        ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ
          = (∑ j : Fin 3, ⟪valueOutput v r u,
                formAct (K j) (dM j ((u : E3)) (valueOutput v r u))⟫_ℝ)
            - 2 * ⟪valueOutput v r u,
                gammaFiber ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ := by
      intro u
      rw [C_def, inner_sub_right, inner_sum, real_inner_smul_right]
    simp only [hexp]
    refine Continuous.sub (continuous_finset_sum _ fun j _ => ?_)
      (continuous_const.mul ?_)
    · simp only [inner_slot_sum]
      exact continuous_finset_sum _ fun s _ =>
        (continuous_value_slot hv r s).mul (continuous_formAct_slot (hdM j) (K j) s)
    · simp only [inner_slot_sum]
      refine continuous_finset_sum _ fun s _ => (continuous_value_slot hv r s).mul ?_
      simp only [gammaFiber_apply]
      exact (((continuous_coord 0).mul (continuous_formAct_slot hM (K 0) s)).add
        ((continuous_coord 1).mul (continuous_formAct_slot hM (K 1) s))).add
        ((continuous_coord 2).mul (continuous_formAct_slot hM (K 2) s))
  refine (integrable_div_height_pow hv hr 1
    (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ) hcont hzero).congr
    (Filter.Eventually.of_forall fun u => ?_)
  simp only [pow_one]

/-! ## The reduced seam and the reduced identity -/

/-- **The operator seam `hIBP`, reduced to the two pointwise slot expansions.** -/
theorem singular_cross_ibp_of_pointwise (hv : SliceCore v) (hr : 0 < r)
    (hexpand : ∀ (u : sphere (0 : E3) 1) (j : Fin 3),
      ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
        = ∑ s : Slot, ∑ t : Slot, KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)))
    (hassemble : ∀ u : sphere (0 : E3) 1,
      (∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
        -((KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
            + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
                - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
          * (slotFun v s (polarR r u) * slotFun v t (polarR r u))))
        = ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)
          - ⟪valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2) :
    (∫ u : sphere (0 : E3) 1, (-2) *
        ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ)
          / ((u : E3) 2)) ∂σplus)
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus :=
  KWSingular036B.singular_cross_ibp_of_expansion hv hr (pair_premise hv hr) hexpand hassemble
    (IL_premise hv hr) (IR_premise hv hr) (IC_premise hv hr) (integrable_inner_A_M hv hr)

/-- **The singular energy identity, reduced to the two pointwise slot expansions.**
Every analytic obligation of the frozen target is now discharged; what remains is finite linear
algebra in the slot basis. -/
theorem singular_energy_identity_of_pointwise (hv : SliceCore v) (hr : 0 < r)
    (hexpand : ∀ (u : sphere (0 : E3) 1) (j : Fin 3),
      ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
        = ∑ s : Slot, ∑ t : Slot, KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)))
    (hassemble : ∀ u : sphere (0 : E3) 1,
      (∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
        -((KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
            + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
                - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
          * (slotFun v s (polarR r u) * slotFun v t (polarR r u))))
        = ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)
          - ⟪valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2) :
    ES v r = ET v r + EM v r + EC v r :=
  KWSingular036.singular_energy_identity_of_ibp hv hr
    (singular_cross_ibp_of_pointwise hv hr hexpand hassemble)

#print axioms pair_premise
#print axioms IL_premise
#print axioms IR_premise
#print axioms IC_premise
#print axioms singular_cross_ibp_of_pointwise
#print axioms singular_energy_identity_of_pointwise

end KWSingular036Q
