import Split228
import LeafOGauge134

/-!
# Job energy-stepc3-s11-lean-245 (ENERGY-STEPC3-S11-Lean): Lean twin of StepC3 leaf S11* (D1 disk form)

`P_ordStar d R hR` is 239 PROOF.md row S11 with the reviewer correction D1 (239 REVIEW:30-34): `D` is a
Euclidean planar disk whose closure avoids `(center d j, 0)` for both `j`.  It is proved from the accepted
134 `leafO` (O1 on `gaugeInv θ v`, O2 on `v`), the accepted 121 norm identity `coreElement_norm_sq`, the
accepted 147 `restrictKE_spec`, and one named hypothesis `AOTyped d`: the 081 A_O disk bound in its
typed-layer (absorbed) form, which also carries the global extension of θ (134 R-global-θ).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWEnergyStepC3S11Lean245

open MeasureTheory Set

/-- 239 row I2: the ordinary strip over a planar set `D`. -/
def strip (D : Set (ℝ × ℝ)) (δ : ℝ) : Set KWA3StaticSlices.SpatialPoint :=
  setOf (fun z : KWA3StaticSlices.SpatialPoint => (z 0, z 1) ∈ D ∧ 0 < z 2 ∧ z 2 < δ)

/-- 239 row I1: Euclidean radius ball. -/
def rBall (ρ : ℝ) : Set KWA3StaticSlices.SpatialPoint :=
  setOf (fun z : KWA3StaticSlices.SpatialPoint => Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ≤ ρ)

/-- 239 row I2 `rootFree`. -/
def rootFree (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) : Prop :=
  Bornology.IsBounded D ∧ ∀ j : Fin 2, (KWTargetApproximation.center d j, (0 : ℝ)) ∉ closure D

/-- 239 D1: `rootFree` strengthened to a Euclidean planar disk. -/
def diskD1 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) : Prop :=
  rootFree d D ∧ ∃ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧
    D = setOf (fun x : ℝ × ℝ => (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < ρ ^ 2)

/-- **S11\*** (239 accepted_scope (a), D1 corrected form). -/
def P_ordStar (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) : Prop :=
  ∀ D : Set (ℝ × ℝ), diskD1 d D → ∃ dD LD : ℝ, 0 < dD ∧ 0 ≤ LD ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ strip D dD ∩ rBall (7 * R / 4) →
      ‖KWE3JetCarrier121.coreElement v hv‖ ≤
        2 * Real.sqrt 5 * ‖hm.toLp (KWE3HExt146.Hpt d v)‖ +
          LD * ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖

/-- **Named hypothesis A_O** (081 accepted_claim, REVIEW:26-32, typed layer).  For each D1 disk there are a
height `d_D > 0`, a globally smooth phase `θ` (081's `arg P` on `D⁺`, extended: 134 R-global-θ) with slope
`≤ L` on the strip, such that for `w = T_g⁻¹ v = gaugeInv θ v`,
`‖H₀ w‖₂ ≤ ‖H v‖₂ + ‖W_D w‖₂ ≤ ‖H v‖₂ + (1/(2√5))·‖w‖_E3` (081: `√5 sup y|W_D| < 1/2`, `‖w/y‖₂ ≤ ‖w‖_E3`). -/
def AOTyped (d : KWTargetApproximation.Data) : Prop :=
  ∀ D : Set (ℝ × ℝ), diskD1 d D → ∃ (dD : ℝ) (θ : KWA3StaticSlices.SpatialPoint → ℝ) (L : ℝ),
    0 < dD ∧ 0 ≤ L ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
    (∀ z ∈ strip D dD, ‖fderiv ℝ θ z‖ ≤ L) ∧
    ∀ (v : KWA3StaticSlices.SliceCorrection) (_hv : KWA3SliceCore.SliceCore v)
      (hm : MeasureTheory.MemLp (KWE3HExt146.Hpt d v) 2 KWA3SliceMeasure.spatialMeasure),
      tsupport (KWA3SliceCore.sliceValue v) ⊆ strip D dD →
      Real.sqrt (∫ z, KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z ∂KWA3SliceMeasure.spatialMeasure) ≤
        ‖hm.toLp (KWE3HExt146.Hpt d v)‖ + 1 / (2 * Real.sqrt 5) *
          Real.sqrt (∫ z, KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z
            ∂KWA3SliceMeasure.spatialMeasure)

/-- Link row 1 (spatialDensity ↔ ‖coreElement‖), from accepted 121 `coreElement_norm_sq`. -/
theorem link_E3 (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    ‖KWE3JetCarrier121.coreElement v hv‖ =
      Real.sqrt (∫ z, KWA3SliceEnergy.spatialDensity v z ∂KWA3SliceMeasure.spatialMeasure) := by
  rw [← KWE3JetCarrier121.coreElement_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem rBall_sub_KsetE (R : ℝ) (hR : 0 ≤ R) : rBall (7 * R / 4) ⊆ KWE3RestrictK147Rev.KsetE R := by
  intro z hz
  show Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ≤ 2 * R + 1
  have : Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ≤ 7 * R / 4 := hz
  linarith

theorem coeff_sq (v : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint) :
    ‖(WithLp.equiv 2 (KWRegularityImports.Slot → ℝ)).symm
        (fun i => KWCSliceJets.sliceCoefficient v z i)‖ ^ 2 = KWLeafO112.valueDensity v z := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp only [WithLp.equiv_symm_pi_apply, Real.norm_eq_abs, sq_abs]
  unfold KWLeafO112.valueDensity KWCSliceJets.sliceCoefficient
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  simp

/-- Link row 3 (valueDensity ↔ restrictKE): for `v` supported in `rBall (7R/4)`,
`‖v‖₂ = ‖restrictKE R hR (coreElement v hv)‖`. -/
theorem link_vD (R : ℝ) (hR : 0 ≤ R) (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (hs : tsupport (KWA3SliceCore.sliceValue v) ⊆ rBall (7 * R / 4)) :
    Real.sqrt (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure) =
      ‖KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)‖ := by
  set X := KWE3RestrictK147Rev.restrictKE R hR (KWE3JetCarrier121.coreElement v hv)
  have hsq : ‖X‖ ^ 2 = ∫ z, KWLeafO112.valueDensity v z
      ∂(KWA3SliceMeasure.spatialMeasure.restrict (KWE3RestrictK147Rev.KsetE R)) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(KWE3RestrictK147Rev.restrictKE_spec R hR).1 v hv] with z hz
    rw [real_inner_self_eq_norm_sq, hz, coeff_sq]
  have hout : ∀ z ∉ KWE3RestrictK147Rev.KsetE R, KWLeafO112.valueDensity v z = 0 := by
    intro z hz
    apply KWLeafO134.vD_zero
    by_contra hne
    exact hz (rBall_sub_KsetE R hR (hs (subset_tsupport _ (Function.mem_support.2 hne))))
  have hint : ∫ z, KWLeafO112.valueDensity v z
      ∂(KWA3SliceMeasure.spatialMeasure.restrict (KWE3RestrictK147Rev.KsetE R)) =
      ∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  rw [← hint, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **S11\* proved** from 134 `leafO` and the named A_O hypothesis (guarded as in 239). -/
theorem P_ordStar_of_AO (d : KWTargetApproximation.Data)
    (_hd : KWTargetApproximation.ValidData d) (_hs : KWMinimumTarget.ScalarData d)
    (hAO : AOTyped d) (R : ℝ) (hR : 0 ≤ R) : P_ordStar d R hR := by
  intro D hD
  obtain ⟨dD, θ, L, hdD, hL0, hθ, hLθ, hab⟩ := hAO D hD
  refine ⟨dD, L, hdD, hL0, fun v hv hm hsupp => ?_⟩
  have hw := KWLeafO134.gauge_core θ hθ v hv
  set Ev := Real.sqrt (∫ z, KWA3SliceEnergy.spatialDensity v z ∂KWA3SliceMeasure.spatialMeasure)
  set Ew := Real.sqrt (∫ z, KWA3SliceEnergy.spatialDensity (KWLeafO112.gaugeInv θ v) z
    ∂KWA3SliceMeasure.spatialMeasure)
  set Hw := Real.sqrt (∫ z, KWLeafO112.H0Density (KWLeafO112.gaugeInv θ v) z ∂KWA3SliceMeasure.spatialMeasure)
  set N := ‖hm.toLp (KWE3HExt146.Hpt d v)‖
  have s5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have s5sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  -- O1 on w
  have hO1 : Ew ≤ Real.sqrt 5 * Hw := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (KWLeafO134.leafO.1 _ hw)
  -- A_O absorption
  have hA : Hw ≤ N + 1 / (2 * Real.sqrt 5) * Ew := hab v hv hm (hsupp.trans inter_subset_left)
  have hEw : Ew ≤ 2 * Real.sqrt 5 * N := by
    have h1 : Real.sqrt 5 * Hw ≤ Real.sqrt 5 * N + 1 / 2 * Ew := by
      have := mul_le_mul_of_nonneg_left hA s5.le
      have e : Real.sqrt 5 * (1 / (2 * Real.sqrt 5) * Ew) = 1 / 2 * Ew := by
        have h5 := s5.ne'
        first
          | (field_simp; ring)
          | field_simp
          | (rw [one_div, mul_inv, ← mul_assoc, ← mul_assoc, mul_comm (Real.sqrt 5) 2⁻¹, mul_assoc 2⁻¹,
              mul_inv_cancel₀ h5, mul_one, one_div])
      linarith
    linarith
  -- O2 on v
  have hLv : ∀ z ∈ tsupport (KWA3SliceCore.sliceValue v), ‖fderiv ℝ θ z‖ ≤ L :=
    fun z hz => hLθ z (hsupp hz).1
  have hO2 : Ev ≤ Ew + L * Real.sqrt (∫ z, KWLeafO112.valueDensity v z ∂KWA3SliceMeasure.spatialMeasure) :=
    (KWLeafO134.leafO.2 θ L hθ v hv hLv).1
  rw [link_vD R hR v hv (hsupp.trans inter_subset_right)] at hO2
  rw [link_E3]
  linarith

end KWEnergyStepC3S11Lean245

#check @KWEnergyStepC3S11Lean245.P_ordStar
#check @KWEnergyStepC3S11Lean245.P_ordStar_of_AO
set_option pp.all true in
#print KWEnergyStepC3S11Lean245.P_ordStar
#print axioms KWEnergyStepC3S11Lean245.P_ordStar_of_AO
#print axioms KWEnergyStepC3S11Lean245.link_vD
#print axioms KWEnergyStepC3S11Lean245.link_E3
