import Input2RootpointOrdinaryCollar196
import Input2OrdinaryCompactMultiplier196
import Input2OrdinaryPlateauLocalMass199
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff Topology InnerProductSpace ComplexInnerProductSpace
namespace Input2RootpointLocalMass855
theorem rootpoint_local_inverse_height_mass
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hhalf : K ⊆ {x : X3 | 0 ≤ x 2})
    (hroots : Disjoint K ({![d.a, 0, 0], ![-d.a, 0, 0]} : Set X3))
    :
    Integrable (K.indicator (fun x : X3 =>
      ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 / x 2)) muX := by
  obtain ⟨h, hh, hcollar⟩ :=
    Input2RootpointOrdinaryCollar196.compact_rootpoint_ordinary_collar d K hK hhalf hroots
  let L : Set X3 := K ∩ {x : X3 | x 2 ≤ h}
  have hL : IsCompact L :=
    hK.inter_right (isClosed_le (continuous_apply (2 : Fin 3)) continuous_const)
  have hBL : ∀ x ∈ L, 0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1] :=
    fun x hxL => hcollar x hxL.1 hxL.2
  obtain ⟨chi, hchi, hchi_cs, hchi_ord, hchi_one, hchi_bound⟩ :=
    Input2OrdinaryCompactMultiplier196.ordinary_compact_multiplier d L hL hBL
  exact Input2OrdinaryPlateauLocalMass199.localized_inverse_height_mass
    d hs u K hK h hh chi hchi hchi_cs
    (fun x hx => hchi_ord hx)
    hchi_bound
    (fun x hxK hxh => hchi_one x ⟨hxK, hxh⟩)

theorem rootpoint_supported_inverse_height_mass
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hhalf : K ⊆ {x : X3 | 0 ≤ x 2})
    (hroots : Disjoint K ({![d.a, 0, 0], ![-d.a, 0, 0]} : Set X3))
    (hu : ∀ᵐ x ∂muX, x ∉ K → ((u : Carrier muX) : X3 → CValue) x = 0) :
    Integrable (fun x : X3 =>
      ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 / x 2) muX := by
  have hloc := rootpoint_local_inverse_height_mass d hs u K hK hhalf hroots
  refine hloc.congr ?_
  filter_upwards [hu] with x hxu
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
  · rw [Set.indicator_of_not_mem hxK, hxu hxK, norm_zero, sq, zero_mul, zero_div]

theorem rootpoint_supported_error_tendsto_and_diagonal
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hhalf : K ⊆ {x : X3 | 0 ≤ x 2})
    (hroots : Disjoint K ({![d.a, 0, 0], ![-d.a, 0, 0]} : Set X3))
    (hu : ∀ᵐ x ∂muX, x ∉ K → ((u : Carrier muX) : X3 → CValue) x = 0) :
    let f : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
    let b0 : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
    let theta : ℝ → X3 → ℝ := fun delta x => b0 (x 2 / delta)
    let error : ℝ → X3 → ℂ := fun delta x =>
      ((theta delta x *
        fderiv ℝ (theta delta) x (Pi.single (2 : Fin 3) 1) : ℝ) : ℂ) *
        (⟪KWPairPrincipal314.principal 2 (f x), f x⟫_ℂ -
          ⟪f x, KWPairPrincipal314.principal 2 (f x)⟫_ℂ)
    (∀ delta : ℝ, 0 < delta → Integrable (error delta) muX) ∧
      Filter.Tendsto (fun delta : ℝ => ∫ x, error delta x ∂muX)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (0 : ℂ)) ∧
      ⟪(LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX),
        (u : Carrier muX)⟫_ℂ =
        ⟪(u : Carrier muX),
          (LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX)⟫_ℂ :=
  Input2WeightedCompactDiagonal166.error_tendsto_and_diagonal d hs.1 u K hK hu
    (rootpoint_supported_inverse_height_mass d hs u K hK hhalf hroots hu)
end Input2RootpointLocalMass855
