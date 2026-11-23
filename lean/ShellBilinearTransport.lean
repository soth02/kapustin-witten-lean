import ShellPairingInterface

/-! # Packet 019, helper B: bilinear transport of the value lift

`liftGenLp` is additive (from the accepted `liftGenLp_sub`), so the polarization identity turns
the accepted norm identity `‖Lη φ‖² = cV ‖φ‖²` into the inner-product identity
`⟪Lη φ, Lη ψ⟫ = cV ⟪φ, ψ⟫`, which is then read as an integral identity on the representatives
(spatial measure, then full volume through the accepted Bochner bridge). -/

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

theorem liftGenLp_zero {g : ℝ → ℝ} (hg : Measurable g) (hfin : cVE g < (⊤ : ℝ≥0∞)) :
    liftGenLp hg hfin (0 : Lp ℝ 2 σplus) = 0 := by
  have h := liftGenLp_sub hg hfin (0 : Lp ℝ 2 σplus) 0
  simpa using h

theorem liftGenLp_add {g : ℝ → ℝ} (hg : Measurable g) (hfin : cVE g < (⊤ : ℝ≥0∞))
    (φ ψ : Lp ℝ 2 σplus) :
    liftGenLp hg hfin (φ + ψ) = liftGenLp hg hfin φ + liftGenLp hg hfin ψ := by
  have h1 : φ + ψ = φ - (0 - ψ) := by abel
  rw [h1, liftGenLp_sub, liftGenLp_sub, liftGenLp_zero]
  abel

theorem inner_liftVLp {η : ℝ → ℝ} (h : AdmissibleBump η) (φ ψ : Lp ℝ 2 σplus) :
    ⟪liftVLp h φ, liftVLp h ψ⟫_ℝ = cV η * ⟪φ, ψ⟫_ℝ := by
  have hadd : liftVLp h (φ + ψ) = liftVLp h φ + liftVLp h ψ :=
    liftGenLp_add h.measurable (cVE_lt_top h) φ ψ
  have e1 := norm_sq_liftVLp h (φ + ψ)
  have e2 := norm_sq_liftVLp h φ
  have e3 := norm_sq_liftVLp h ψ
  rw [hadd] at e1
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [sq] at e1 e2 e3
  rw [e1, e2, e3]
  ring

theorem integral_liftV_mul_liftV {η : ℝ → ℝ} (h : AdmissibleBump η) (φ ψ : Lp ℝ 2 σplus) :
    ∫ z, liftV η (rep φ) z * liftV η (rep ψ) z ∂KWA3SliceMeasure.spatialMeasure
      = cV η * ∫ u, rep φ u * rep ψ u ∂σplus := by
  have hL : ⟪liftVLp h φ, liftVLp h ψ⟫_ℝ
      = ∫ z, liftV η (rep φ) z * liftV η (rep ψ) z ∂KWA3SliceMeasure.spatialMeasure := by
    rw [inner_eq_integral_mul]
    exact integral_congr_ae ((liftVLp_ae_eq h φ).mul (liftVLp_ae_eq h ψ))
  have hR : ⟪φ, ψ⟫_ℝ = ∫ u, rep φ u * rep ψ u ∂σplus := by
    rw [inner_eq_integral_mul]
    exact integral_congr_ae ((rep_ae_eq φ).mul (rep_ae_eq ψ))
  rw [← hL, ← hR]
  exact inner_liftVLp h φ ψ

theorem integral_liftV_mul_liftV_volume {η : ℝ → ℝ} (h : AdmissibleBump η) (φ ψ : Lp ℝ 2 σplus) :
    ∫ z, liftV η (rep φ) z * liftV η (rep ψ) z ∂(volume : Measure SpatialPoint)
      = cV η * ∫ u, rep φ u * rep ψ u ∂σplus := by
  rw [← integral_liftV_mul_liftV h φ ψ]
  exact integral_liftGen_mul η (rep φ) (liftV η (rep ψ))

end KWShellAngularPairing

end

#print axioms KWShellAngularPairing.inner_liftVLp
#print axioms KWShellAngularPairing.integral_liftV_mul_liftV_volume
