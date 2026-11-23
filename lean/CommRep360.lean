import Integrability312
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace KWCommRep360
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx608 KWHx612

theorem test_inner_rep (v : testSpace) (a : Carrier muX) :
    ⟪(KWHx644.testEquiv v : Carrier muX), a⟫_ℂ =
      ∫ x, ⟪v.val x, (a : X3 → CValue) x⟫_ℂ ∂muX := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [KWPair312.qLinear_rep v] with x hv
  exact congrArg (fun z : CValue => ⟪z, (a : X3 → CValue) x⟫_ℂ) hv

theorem action_inner_rep (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (v : testSpace) (a : Carrier muX) :
    ⟪KWHx644.T_d d hs (KWHx644.testEquiv v), a⟫_ℂ =
      ∫ x, ⟪action603 d v.val x, (a : X3 → CValue) x⟫_ℂ ∂muX := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [KWHx644.T_d_rep d hs v] with x hv
  exact congrArg (fun z : CValue => ⟪z, (a : X3 → CValue) x⟫_ℂ) hv

theorem compact_pair_integrable (g : X3 → CValue) (hg : Continuous g)
    (hgc : HasCompactSupport g) (a : Carrier muX) :
    Integrable (fun x => ⟪g x, (a : X3 → CValue) x⟫_ℂ) muX ∧
      Integrable (fun x => ⟪(a : X3 → CValue) x, g x⟫_ℂ) muX := by
  letI : IsFiniteMeasureOnCompacts muX := by unfold muX; infer_instance
  have hmem : MemLp g 2 muX := hg.memLp_of_hasCompactSupport hgc
  constructor
  · apply (L2.integrable_inner (𝕜 := ℂ) (hmem.toLp g) a).congr
    filter_upwards [hmem.coeFn_toLp] with x hx
    exact congrArg (fun z : CValue => ⟪z, (a : X3 → CValue) x⟫_ℂ) hx
  · apply (L2.integrable_inner (𝕜 := ℂ) a (hmem.toLp g)).congr
    filter_upwards [hmem.coeFn_toLp] with x hx
    exact congrArg (fun z : CValue => ⟪(a : X3 → CValue) x, z⟫_ℂ) hx

end KWCommRep360
