import WeightedTransport1542
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2WeightedPolar1542
theorem extended_inverse_radius_identity (c rho : ℝ) (hrho : 0 < rho) :
  let Sigma := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let sigma : Measure Sigma :=
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Sigma | 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}
  let K := Lp CValue 2 sigma
  let L := Lp K 2 (volume : Measure ℝ)
  let point : ℝ → Sigma → X3 := fun R omega j =>
    (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j
  let B : Set X3 :=
    {x | 0 < (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
      (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 < (rho / 2) ^ 2}
  let law : (Carrier muX → L) → Prop := fun P =>
    ∀ g : Carrier muX, ∀ᵐ R ∂(volume : Measure ℝ),
      (((P g : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma]
        (fun omega => if 0 < R ∧ R < rho then
          R • (g : X3 → CValue) (point R omega) else 0)
    ∀ P : Carrier muX →L[ℂ] L, law (fun g => P g) → ∀ g : Carrier muX,
      (∫⁻ R in Ioo 0 (rho / 2), ENNReal.ofReal (‖(P g : ℝ → K) R‖ ^ 2 / R)
        ∂(volume : Measure ℝ)) =
      ∫⁻ x in B, ENNReal.ofReal (‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2)) ∂muX := by
  intro Sigma sigma K L point B law P hP g
  have hfibre : ∀ᵐ R ∂(volume : Measure ℝ), R ∈ Ioo 0 (rho/2) →
      ENNReal.ofReal (‖(P g : ℝ → K) R‖^2 / R) =
        ∫⁻ w, ENNReal.ofReal (‖R • (g : X3 → CValue) (point R w)‖^2 / R) ∂sigma := by
    filter_upwards [hP g] with R hR
    intro hmem
    have hguard : 0 < R ∧ R < rho := ⟨hmem.1, by linarith [hmem.2]⟩
    have hint : Integrable (fun w => ‖(((P g : ℝ → K) R) : Sigma → CValue) w‖^2 / R) sigma :=
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ((P g : ℝ → K) R))).mp
        (Lp.memLp ((P g : ℝ → K) R))).div_const R
    rw [Input2CanonicalAmbientRadial229.l2_norm_sq_eq_integral, ← integral_div,
      ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun w => div_nonneg (sq_nonneg _) (le_of_lt hmem.1))]
    apply lintegral_congr_ae
    filter_upwards [hR] with w hw
    rw [hw, if_pos hguard]
  calc
    _ = ∫⁻ R in Ioo 0 (rho/2), ∫⁻ w,
        ENNReal.ofReal (‖R • (g : X3 → CValue) (point R w)‖^2 / R) ∂sigma :=
      lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr hfibre)
    _ = _ := weighted_transport c (rho/2) (by linarith) g

end Input2WeightedPolar1542
