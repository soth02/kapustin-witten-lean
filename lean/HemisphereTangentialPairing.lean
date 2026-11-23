import HemispherePairingInterface
import TangentialProfiles
import ShellAEBridge

/-! # Packet 020, parent: the actual hemisphere derivative pairing

`core_gamma_tangential_pairing`: for independent core fields `v w` (`SliceCore`) and independent
positive radii `r s`,

    ∫ ⟪Γ(u) T(angularOutput v r u), valueOutput w s u⟫ dσplus
      = ∫ ⟪valueOutput v r u, Γ(u) T(angularOutput w s u)⟫ dσplus.

Route (all accepted or frozen): the full-volume matrix pairing `matrix_coreShell_pairing` (019,
plus sign); slot expansion of both fibre inner products (`inner_slot_sum'`); for each of the 24
slots, the a.e. bridge `LM_shellField_slot_ae_liftV` (helper B: positive height via the pointwise
bridge, negative height vanishing, null equator) and the representative congruence
`liftGen_congr_ae_volume` (helper B) identify the volume integrand with
`liftV η₀ (rep Φ_t) · liftV η₀ (rep Ψ_t)` for the frozen profiles `Φ_t = tangentialSlotLp (angularRep hv r) t`
(helper A: `rep_tangentialSlotLp_ae`) and `Ψ_t = coreProfileLp hw s t` (008); the accepted bilinear
transport `integral_liftV_mul_liftV_volume η₀_admissible` (019) turns each into `cV η₀ · ∫ rep Φ_t rep Ψ_t dσplus`;
summing over slots gives `cV η₀ · (hemisphere pairing)` on both sides, and `cV_η₀_pos` cancels.
`cV` is never replaced by `cD`; the measure is the fixed `σplus`; no normalization is introduced. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWShellAngularPairing

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v w : SliceCorrection}

/-! ## 1. Continuity and volume integrability of the slot products (smooth compactly supported) -/

private theorem continuous_gen' (a : Fin 3 → Fin 3 → ℝ) {F : SpatialPoint → ℝ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) : Continuous (gen a F) := by
  show Continuous fun z => ∑ j : Fin 3, linCoef a j z * spatialCoordDeriv F z j
  exact continuous_finset_sum _ fun j _ =>
    (linCoef_contDiff a j).continuous.mul (continuous_spatialCoordDeriv hF j)

private theorem continuous_LM_slot (hv : SliceCore v) {r : ℝ} (hr : 0 < r) (t : Slot) :
    Continuous fun q => LM (shellField v r) q t := by
  simp only [LM_apply_gen, shellField_apply]
  exact continuous_finset_sum _ fun f _ => continuous_gen' _ (coreShell_contDiff hv hr _)

private theorem integrable_left_slot (hv : SliceCore v) (hw : SliceCore w) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (t : Slot) :
    Integrable (fun q => LM (shellField v r) q t * coreShell w s t q) (volume : Measure SpatialPoint) :=
  ((continuous_LM_slot hv hr t).mul (coreShell_contDiff hw hs t).continuous).integrable_of_hasCompactSupport
    (coreShell_hasCompactSupport s t).mul_left

private theorem integrable_right_slot (hv : SliceCore v) (hw : SliceCore w) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (t : Slot) :
    Integrable (fun q => coreShell v r t q * LM (shellField w s) q t) (volume : Measure SpatialPoint) :=
  ((coreShell_contDiff hv hr t).continuous.mul (continuous_LM_slot hw hs t)).integrable_of_hasCompactSupport
    (coreShell_hasCompactSupport r t).mul_right

/-! ## 2. Slot expansions of the four fibre inner products -/

private theorem left_slot_expand (r s : ℝ) :
    (fun q => ⟪LM (shellField v r) q, shellField w s q⟫_ℝ)
      = fun q => ∑ t : Slot, LM (shellField v r) q t * coreShell w s t q := by
  funext q; rw [inner_slot_sum']; rfl

private theorem right_slot_expand (r s : ℝ) :
    (fun q => ⟪shellField v r q, LM (shellField w s) q⟫_ℝ)
      = fun q => ∑ t : Slot, coreShell v r t q * LM (shellField w s) q t := by
  funext q; rw [inner_slot_sum']; rfl

private theorem left_profile_expand (r s : ℝ) :
    (fun u : sphere (0 : E3) 1 =>
        ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput v r u)), valueOutput w s u⟫_ℝ)
      = fun u => ∑ t : Slot, tangentialProfile v r t u * coreProfile w s t u := by
  funext u; rw [inner_slot_sum']; rfl

private theorem right_profile_expand (r s : ℝ) :
    (fun u : sphere (0 : E3) 1 =>
        ⟪valueOutput v r u, gammaFiber (u : E3) (tangentialTerm (angularOutput w s u))⟫_ℝ)
      = fun u => ∑ t : Slot, coreProfile v r t u * tangentialProfile w s t u := by
  funext u; rw [inner_slot_sum']; rfl

/-! ## 3. Representatives on the hemisphere and σplus integrability -/

private theorem coreProfile_rep_ae (hw : SliceCore w) (s : ℝ) (t : Slot) :
    coreProfile w s t =ᵐ[σplus] rep (coreProfileLp hw s t) :=
  (coreProfileLp_ae_eq hw s t).symm.trans (rep_ae_eq _)

private theorem tangentialProfile_rep_ae (hv : SliceCore v) (r : ℝ) (t : Slot) :
    tangentialProfile v r t =ᵐ[σplus] rep (tangentialSlotLp (angularRep hv r) t) :=
  (rep_tangentialSlotLp_ae hv r t).symm

private theorem integrable_profile_slot_left (hv : SliceCore v) (hw : SliceCore w) (r s : ℝ) (t : Slot) :
    Integrable (fun u => tangentialProfile v r t u * coreProfile w s t u) σplus :=
  (integrable_mul_of_Lp (tangentialSlotLp (angularRep hv r) t) (coreProfileLp hw s t)).congr
    ((tangentialSlotLp_represents hv r t).mul (coreProfileLp_ae_eq hw s t))

private theorem integrable_profile_slot_right (hv : SliceCore v) (hw : SliceCore w) (r s : ℝ) (t : Slot) :
    Integrable (fun u => coreProfile v r t u * tangentialProfile w s t u) σplus :=
  (integrable_mul_of_Lp (coreProfileLp hv r t) (tangentialSlotLp (angularRep hw s) t)).congr
    ((coreProfileLp_ae_eq hv r t).mul (tangentialSlotLp_represents hw s t))

/-! ## 4. One slot: full-volume product = `cV η₀ ·` hemisphere product -/

/-- The volume integrand of slot `t` is a.e. the product of the two value lifts of the
representatives. -/
private theorem left_slot_ae (hv : SliceCore v) (hw : SliceCore w) (r s : ℝ) (t : Slot) :
    (fun q => LM (shellField v r) q t * coreShell w s t q)
      =ᵐ[(volume : Measure SpatialPoint)]
        fun q => liftV η₀ (rep (tangentialSlotLp (angularRep hv r) t)) q
          * liftV η₀ (rep (coreProfileLp hw s t)) q := by
  have a1 : (fun q => LM (shellField v r) q t)
      =ᵐ[(volume : Measure SpatialPoint)] liftV η₀ (rep (tangentialSlotLp (angularRep hv r) t)) :=
    (LM_shellField_slot_ae_liftV hv r t).trans
      (liftGen_congr_ae_volume η₀_admissible.measurable (tangentialProfile_measurable hv r t)
        (rep_measurable _) (tangentialProfile_rep_ae hv r t))
  have a2 : coreShell w s t =ᵐ[(volume : Measure SpatialPoint)] liftV η₀ (rep (coreProfileLp hw s t)) :=
    liftGen_congr_ae_volume η₀_admissible.measurable (coreProfile_measurable hw s t)
      (rep_measurable _) (coreProfile_rep_ae hw s t)
  exact a1.mul a2

private theorem right_slot_ae (hv : SliceCore v) (hw : SliceCore w) (r s : ℝ) (t : Slot) :
    (fun q => coreShell v r t q * LM (shellField w s) q t)
      =ᵐ[(volume : Measure SpatialPoint)]
        fun q => liftV η₀ (rep (coreProfileLp hv r t)) q
          * liftV η₀ (rep (tangentialSlotLp (angularRep hw s) t)) q := by
  have a1 : coreShell v r t =ᵐ[(volume : Measure SpatialPoint)] liftV η₀ (rep (coreProfileLp hv r t)) :=
    liftGen_congr_ae_volume η₀_admissible.measurable (coreProfile_measurable hv r t)
      (rep_measurable _) (coreProfile_rep_ae hv r t)
  have a2 : (fun q => LM (shellField w s) q t)
      =ᵐ[(volume : Measure SpatialPoint)] liftV η₀ (rep (tangentialSlotLp (angularRep hw s) t)) :=
    (LM_shellField_slot_ae_liftV hw s t).trans
      (liftGen_congr_ae_volume η₀_admissible.measurable (tangentialProfile_measurable hw s t)
        (rep_measurable _) (tangentialProfile_rep_ae hw s t))
  exact a1.mul a2

/-- **One slot, left**: the `cV η₀` factor appears exactly once (accepted bilinear transport). -/
private theorem slot_left_eq (hv : SliceCore v) (hw : SliceCore w) (r s : ℝ) (t : Slot) :
    ∫ q, LM (shellField v r) q t * coreShell w s t q ∂(volume : Measure SpatialPoint)
      = cV η₀ * ∫ u, tangentialProfile v r t u * coreProfile w s t u ∂σplus := by
  rw [integral_congr_ae (left_slot_ae hv hw r s t),
    integral_congr_ae ((tangentialProfile_rep_ae hv r t).mul (coreProfile_rep_ae hw s t))]
  exact integral_liftV_mul_liftV_volume η₀_admissible _ _

private theorem slot_right_eq (hv : SliceCore v) (hw : SliceCore w) (r s : ℝ) (t : Slot) :
    ∫ q, coreShell v r t q * LM (shellField w s) q t ∂(volume : Measure SpatialPoint)
      = cV η₀ * ∫ u, coreProfile v r t u * tangentialProfile w s t u ∂σplus := by
  rw [integral_congr_ae (right_slot_ae hv hw r s t),
    integral_congr_ae ((coreProfile_rep_ae hv r t).mul (tangentialProfile_rep_ae hw s t))]
  exact integral_liftV_mul_liftV_volume η₀_admissible _ _

/-! ## 5. Both full-volume pairings as `cV η₀ ·` hemisphere pairings -/

theorem volume_left_eq_hemisphere (hv : SliceCore v) (hw : SliceCore w) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫ q, ⟪LM (shellField v r) q, shellField w s q⟫_ℝ ∂(volume : Measure SpatialPoint)
      = cV η₀ * ∫ u, ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput v r u)), valueOutput w s u⟫_ℝ ∂σplus := by
  rw [left_slot_expand, left_profile_expand,
    integral_finset_sum _ (fun t _ => integrable_left_slot hv hw hr hs t),
    integral_finset_sum _ (fun t _ => integrable_profile_slot_left hv hw r s t), Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => slot_left_eq hv hw r s t

theorem volume_right_eq_hemisphere (hv : SliceCore v) (hw : SliceCore w) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫ q, ⟪shellField v r q, LM (shellField w s) q⟫_ℝ ∂(volume : Measure SpatialPoint)
      = cV η₀ * ∫ u, ⟪valueOutput v r u, gammaFiber (u : E3) (tangentialTerm (angularOutput w s u))⟫_ℝ ∂σplus := by
  rw [right_slot_expand, right_profile_expand,
    integral_finset_sum _ (fun t _ => integrable_right_slot hv hw hr hs t),
    integral_finset_sum _ (fun t _ => integrable_profile_slot_right hv hw r s t), Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => slot_right_eq hv hw r s t

/-! ## 6. The frozen consumer -/

theorem integrable_core_gamma_tangential_left (hv : SliceCore v) (hw : SliceCore w) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput v r u)), valueOutput w s u⟫_ℝ) σplus := by
  rw [left_profile_expand]
  exact integrable_finset_sum _ fun t _ => integrable_profile_slot_left hv hw r s t

theorem integrable_core_gamma_tangential_right (hv : SliceCore v) (hw : SliceCore w) (r s : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, gammaFiber (u : E3) (tangentialTerm (angularOutput w s u))⟫_ℝ) σplus := by
  rw [right_profile_expand]
  exact integrable_finset_sum _ fun t _ => integrable_profile_slot_right hv hw r s t

/-- **Hemisphere derivative pairing** for independent core fields and independent positive radii,
with the actual `σplus`, the 24-slot Euclidean pairing and a plus sign. -/
theorem core_gamma_tangential_pairing (hv : SliceCore v) (hw : SliceCore w) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u, ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput v r u)),
      valueOutput w s u⟫_ℝ ∂σplus)
      = ∫ u, ⟪valueOutput v r u,
        gammaFiber (u : E3) (tangentialTerm (angularOutput w s u))⟫_ℝ ∂σplus := by
  have h := matrix_coreShell_pairing hv hw hr hs
  rw [volume_left_eq_hemisphere hv hw hr hs, volume_right_eq_hemisphere hv hw hr hs] at h
  exact mul_left_cancel₀ cV_η₀_pos.ne' h

end KWShellAngularPairing

end

#print axioms KWShellAngularPairing.core_gamma_tangential_pairing
#print axioms KWShellAngularPairing.integrable_core_gamma_tangential_left
#print axioms KWShellAngularPairing.integrable_core_gamma_tangential_right
