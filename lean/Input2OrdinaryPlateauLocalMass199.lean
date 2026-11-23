import CommDomain371
import Input2OrdinaryGlobalMass837
import Input2WeightedCompactDiagonal166
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff Topology InnerProductSpace ComplexInnerProductSpace
namespace Input2OrdinaryPlateauLocalMass199
theorem localized_inverse_height_mass
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (K : Set X3) (hK : IsCompact K)
    (h : ℝ) (hh : 0 < h)
    (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchi_cs : HasCompactSupport chi)
    (hchi_ord : ∀ x ∈ tsupport chi,
      0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1])
    (hchi_bound : ∃ C : ℝ, ∀ x, |chi x| ≤ C ∧
      ∀ j : Fin 3, |fderiv ℝ chi x (Pi.single j 1)| ≤ C)
    (hplateau : ∀ x ∈ K, x 2 ≤ h → chi x = 1) :
    Integrable (K.indicator (fun x : X3 =>
      ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 / x 2)) muX := by
  obtain ⟨v, hv, -⟩ := KWCommDomain371.comm_domain d hs.1 chi hchi hchi_bound u
  let u0 : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let v0 : X3 → CValue := ((v : Carrier muX) : X3 → CValue)
  have hv_supp : ∀ᵐ x ∂muX, x ∉ tsupport chi → v0 x = 0 := by
    filter_upwards [hv] with x hvx hnot
    dsimp only [v0]
    rw [hvx, image_eq_zero_of_nmem_tsupport hnot, Complex.ofReal_zero, zero_smul]
  have hMv : Integrable (fun x : X3 => ‖v0 x‖ ^ 2 / x 2) muX :=
    Input2OrdinaryGlobalMass837.ordinary_global_inverse_height_mass
      d hs v (tsupport chi) hchi_cs hchi_ord hv_supp
  have hu0_mem : MemLp u0 2 muX := Lp.memLp (u : Carrier muX)
  have hm_u : Integrable (fun x : X3 => ‖u0 x‖ ^ 2) muX :=
    (memLp_two_iff_integrable_sq_norm hu0_mem.aestronglyMeasurable).mp hu0_mem
  have hmaj : Integrable (fun x : X3 => ‖v0 x‖ ^ 2 / x 2 + h⁻¹ * ‖u0 x‖ ^ 2) muX :=
    hMv.add (hm_u.const_mul h⁻¹)
  have hMu_aesm : AEStronglyMeasurable (fun x : X3 => ‖u0 x‖ ^ 2 / x 2) muX :=
    Input2WeakMassRegularizedBound180.aestronglyMeasurable_div_height hm_u.aestronglyMeasurable
  have hind_aesm : AEStronglyMeasurable
      (K.indicator (fun x : X3 => ‖u0 x‖ ^ 2 / x 2)) muX :=
    hMu_aesm.indicator hK.isClosed.measurableSet
  have hpos : ∀ᵐ x ∂muX, 0 < x 2 := by
    have hm : MeasurableSet {x : X3 | 0 < x 2} :=
      measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))
    exact ae_restrict_mem hm
  refine hmaj.mono' hind_aesm ?_
  filter_upwards [hpos, hv] with x hy0 hvx
  have hmv_nn : 0 ≤ ‖v0 x‖ ^ 2 / x 2 := div_nonneg (sq_nonneg ‖v0 x‖) hy0.le
  have hmu_nn : 0 ≤ ‖u0 x‖ ^ 2 := sq_nonneg ‖u0 x‖
  have htail_nn : 0 ≤ h⁻¹ * ‖u0 x‖ ^ 2 := mul_nonneg (inv_nonneg.mpr hh.le) hmu_nn
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK, Real.norm_of_nonneg (div_nonneg hmu_nn hy0.le)]
    by_cases hxh : x 2 ≤ h
    · have hv_eq : v0 x = u0 x := by
        dsimp only [v0, u0]
        rw [hvx, hplateau x hxK hxh, Complex.ofReal_one, one_smul]
      rw [hv_eq]
      exact le_add_of_nonneg_right htail_nn
    · have hx_ge : h ≤ x 2 := (not_le.mp hxh).le
      have hle_tail : ‖u0 x‖ ^ 2 / x 2 ≤ h⁻¹ * ‖u0 x‖ ^ 2 := by
        rw [div_le_iff₀ hy0]
        have hh_ne : h ≠ 0 := ne_of_gt hh
        calc ‖u0 x‖ ^ 2
            = (h⁻¹ * h) * ‖u0 x‖ ^ 2 := by rw [inv_mul_cancel₀ hh_ne, one_mul]
          _ = (h⁻¹ * ‖u0 x‖ ^ 2) * h := by ring
          _ ≤ (h⁻¹ * ‖u0 x‖ ^ 2) * x 2 :=
            mul_le_mul_of_nonneg_left hx_ge htail_nn
      linarith
  · rw [Set.indicator_of_not_mem hxK, norm_zero]
    exact add_nonneg hmv_nn htail_nn

theorem supported_inverse_height_mass
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (K : Set X3) (hK : IsCompact K)
    (h : ℝ) (hh : 0 < h)
    (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchi_cs : HasCompactSupport chi)
    (hchi_ord : ∀ x ∈ tsupport chi,
      0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1])
    (hchi_bound : ∃ C : ℝ, ∀ x, |chi x| ≤ C ∧
      ∀ j : Fin 3, |fderiv ℝ chi x (Pi.single j 1)| ≤ C)
    (hplateau : ∀ x ∈ K, x 2 ≤ h → chi x = 1)
    (hu : ∀ᵐ x ∂muX, x ∉ K → ((u : Carrier muX) : X3 → CValue) x = 0) :
    Integrable (fun x : X3 =>
      ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 / x 2) muX := by
  have hloc :=
    localized_inverse_height_mass d hs u K hK h hh chi hchi hchi_cs hchi_ord hchi_bound hplateau
  refine hloc.congr ?_
  filter_upwards [hu] with x hxu
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
  · rw [Set.indicator_of_not_mem hxK, hxu hxK, norm_zero, sq, zero_mul, zero_div]

theorem supported_error_tendsto_and_diagonal
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (K : Set X3) (hK : IsCompact K)
    (h : ℝ) (hh : 0 < h)
    (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hchi_cs : HasCompactSupport chi)
    (hchi_ord : ∀ x ∈ tsupport chi,
      0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1])
    (hchi_bound : ∃ C : ℝ, ∀ x, |chi x| ≤ C ∧
      ∀ j : Fin 3, |fderiv ℝ chi x (Pi.single j 1)| ≤ C)
    (hplateau : ∀ x ∈ K, x 2 ≤ h → chi x = 1)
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
    (supported_inverse_height_mass d hs u K hK h hh chi hchi hchi_cs hchi_ord hchi_bound
      hplateau hu)
end Input2OrdinaryPlateauLocalMass199
