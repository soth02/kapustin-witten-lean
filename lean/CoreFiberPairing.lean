import SymmetryInterface

/-! # Packet 021 helper A: the reduced core fibre pairing identity

Proves the frozen `CoreFiberPairing` proposition of `SymmetryInterface`: for independent core fields `v, w`
and independent positive radii `r, s`, the `σplus` integral of `⟪bFiber u (x_v) (y_v), x_w⟫` equals that of
`⟪x_v, bFiber u (x_w) (y_w)⟫`, with the literal accepted `bFiber = -Γ(T + V) - I`.

Route: every integrand is expanded pointwise through `bFiber_expand`/`gammaFiber_add` into the tangential,
potential and value/value pairings.  Integrability of the full `bFiber`/value pairings and of the value/value
pairing comes from the `L2` representatives (`L2.integrable_inner` + the accepted a.e. representations), the
tangential pairings are integrable by accepted 020, and the split potential pairings are their algebraic
difference.  Only then are integrals distributed.  The potential pairing is symmetric `σplus`-a.e. by the
accepted 018 identity on the open upper hemisphere (`ae_pos_height`); the tangential integrals are equal by
accepted 020; the value/value pairing is literally the same on both sides.  No symmetry is assumed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWAngularCoreSymmetry

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWAngularCoreUnique KWCRadialInterface
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Integrability from the `L2` representatives -/

/-- The full value/`bFiber` pairing is integrable: it is `σplus`-a.e. the `L2` product of
`J (corePoint hv hr)` and `B (corePoint hw hs)`. -/
theorem integrable_core_value_bFiber_right {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, bFiber (u : E3) (valueOutput w s u) (angularOutput w s u)⟫_ℝ) σplus := by
  have h0 : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪(J (corePoint hv hr)) u, (B (corePoint hw hs)) u⟫_ℝ) σplus :=
    L2.integrable_inner _ _
  refine h0.congr ?_
  filter_upwards [valueRep_represents hv r, B_represents (corePoint hw hs),
    valueRep_represents hw s, angularRep_represents hw s] with u hu1 hu2 hu3 hu4
  show ⟪valueRep hv r u, B (corePoint hw hs) u⟫_ℝ = _
  rw [hu1, hu2]
  show ⟪valueOutput v r u, bFiber (u : E3) (valueRep hw s u) (angularRep hw s u)⟫_ℝ = _
  rw [hu3, hu4]

/-- The mirrored `bFiber`/value pairing is integrable. -/
theorem integrable_core_value_bFiber_left {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪bFiber (u : E3) (valueOutput v r u) (angularOutput v r u), valueOutput w s u⟫_ℝ) σplus := by
  have h0 : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪(B (corePoint hv hr)) u, (J (corePoint hw hs)) u⟫_ℝ) σplus :=
    L2.integrable_inner _ _
  refine h0.congr ?_
  filter_upwards [valueRep_represents hw s, B_represents (corePoint hv hr),
    valueRep_represents hv r, angularRep_represents hv r] with u hu1 hu2 hu3 hu4
  show ⟪B (corePoint hv hr) u, valueRep hw s u⟫_ℝ = _
  rw [hu1, hu2]
  show ⟪bFiber (u : E3) (valueRep hv r u) (angularRep hv r u), valueOutput w s u⟫_ℝ = _
  rw [hu3, hu4]

/-- The value/value pairing is integrable (product of two `L2` representatives). -/
theorem integrable_core_value_value {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 => ⟪valueOutput v r u, valueOutput w s u⟫_ℝ) σplus := by
  have h0 : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪(valueRep hv r) u, (valueRep hw s) u⟫_ℝ) σplus :=
    L2.integrable_inner _ _
  refine h0.congr ?_
  filter_upwards [valueRep_represents hv r, valueRep_represents hw s] with u hu1 hu2
  show ⟪valueRep hv r u, valueRep hw s u⟫_ℝ = _
  rw [hu1, hu2]

/-! ## 2. Pointwise fibre expansions (finite algebra, no measure) -/

private theorem pair_left_expand (n : E3) (x x' : ValueVec) (y : AngularValue) :
    ⟪bFiber n x y, x'⟫_ℝ
      = -⟪gammaFiber n (tangentialTerm y), x'⟫_ℝ
          - ⟪gammaFiber n (potentialTerm n x y), x'⟫_ℝ - ⟪x, x'⟫_ℝ := by
  rw [bFiber_expand, gammaFiber_add, inner_sub_left, inner_neg_left, inner_add_left]
  ring

private theorem pair_right_expand (n : E3) (x x' : ValueVec) (y : AngularValue) :
    ⟪x', bFiber n x y⟫_ℝ
      = -⟪x', gammaFiber n (tangentialTerm y)⟫_ℝ
          - ⟪x', gammaFiber n (potentialTerm n x y)⟫_ℝ - ⟪x', x⟫_ℝ := by
  rw [bFiber_expand, gammaFiber_add, inner_sub_right, inner_neg_right, inner_add_right]
  ring

/-! ## 3. Integrability of the split potential pairings (algebraic difference) -/

theorem integrable_core_gamma_potential_left {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪gammaFiber (u : E3) (potentialTerm (u : E3) (valueOutput v r u) (angularOutput v r u)),
        valueOutput w s u⟫_ℝ) σplus := by
  have h := ((integrable_core_value_bFiber_left hv hw hr hs).neg.sub
    (integrable_core_gamma_tangential_left hv hw r s)).sub (integrable_core_value_value hv hw hr hs)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.neg_apply, Pi.sub_apply]
  rw [pair_left_expand]
  ring

theorem integrable_core_gamma_potential_right {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u,
        gammaFiber (u : E3) (potentialTerm (u : E3) (valueOutput w s u) (angularOutput w s u))⟫_ℝ) σplus := by
  have h := ((integrable_core_value_bFiber_right hv hw hr hs).neg.sub
    (integrable_core_gamma_tangential_right hv hw r s)).sub (integrable_core_value_value hv hw hr hs)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [Pi.neg_apply, Pi.sub_apply]
  rw [pair_right_expand]
  ring

/-! ## 4. The reduced core fibre pairing identity -/

/-- **Core fibre pairing.**  The difference of the two integrands is, `σplus`-a.e. (open upper hemisphere),
the difference of the two tangential pairings (the potential pairings cancel by accepted 018, the value/value
pairing is literally shared); its integral vanishes by accepted 020. -/
theorem core_bFiber_pairing : CoreFiberPairing := by
  unfold CoreFiberPairing
  intro v w hv hw r s hr hs
  set L : sphere (0 : E3) 1 → ℝ := fun u =>
    ⟪bFiber (u : E3) (valueOutput v r u) (angularOutput v r u), valueOutput w s u⟫_ℝ with hL
  set R : sphere (0 : E3) 1 → ℝ := fun u =>
    ⟪valueOutput v r u, bFiber (u : E3) (valueOutput w s u) (angularOutput w s u)⟫_ℝ with hR
  set TL : sphere (0 : E3) 1 → ℝ := fun u =>
    ⟪gammaFiber (u : E3) (tangentialTerm (angularOutput v r u)), valueOutput w s u⟫_ℝ with hTL
  set TR : sphere (0 : E3) 1 → ℝ := fun u =>
    ⟪valueOutput v r u, gammaFiber (u : E3) (tangentialTerm (angularOutput w s u))⟫_ℝ with hTR
  show (∫ u, L u ∂σplus) = ∫ u, R u ∂σplus
  have hLi : Integrable L σplus := integrable_core_value_bFiber_left hv hw hr hs
  have hRi : Integrable R σplus := integrable_core_value_bFiber_right hv hw hr hs
  have hTLi : Integrable TL σplus := integrable_core_gamma_tangential_left hv hw r s
  have hTRi : Integrable TR σplus := integrable_core_gamma_tangential_right hv hw r s
  have key : (fun u => L u - R u) =ᵐ[σplus] fun u => TR u - TL u := by
    filter_upwards [ae_pos_height] with u hu
    simp only [hL, hR, hTL, hTR]
    rw [pair_left_expand, pair_right_expand, core_gamma_potential_pairing v w r s hr hs u hu]
    ring
  have h1 : ∫ u, (L u - R u) ∂σplus = ∫ u, (TR u - TL u) ∂σplus := integral_congr_ae key
  have h2 : ∫ u, (L u - R u) ∂σplus = (∫ u, L u ∂σplus) - ∫ u, R u ∂σplus := integral_sub hLi hRi
  have h3 : ∫ u, (TR u - TL u) ∂σplus = (∫ u, TR u ∂σplus) - ∫ u, TL u ∂σplus := integral_sub hTRi hTLi
  have h4 : ∫ u, TL u ∂σplus = ∫ u, TR u ∂σplus := core_gamma_tangential_pairing hv hw hr hs
  linarith

end KWAngularCoreSymmetry

#print axioms KWAngularCoreSymmetry.core_bFiber_pairing
#print axioms KWAngularCoreSymmetry.integrable_core_value_bFiber_right
#print axioms KWAngularCoreSymmetry.integrable_core_value_bFiber_left
#print axioms KWAngularCoreSymmetry.integrable_core_value_value
#print axioms KWAngularCoreSymmetry.integrable_core_gamma_potential_left
#print axioms KWAngularCoreSymmetry.integrable_core_gamma_potential_right
