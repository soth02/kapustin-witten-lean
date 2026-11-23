import Input2WholeBallAmbientPolar229
import CurryIso312R277
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2CanonicalAmbientRadial229

/-- Generic `L²` norm-square identity `‖f‖² = ∫ ‖f a‖² dμ` for the canonical representative
(no inner product is used). -/
theorem l2_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ a, ‖(f : α → E) a‖ ^ 2 ∂μ := by
  have hnn : 0 ≤ ∫ a, ‖(f : α → E) a‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  rw [Lp.norm_def,
    MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top (Lp.memLp f)]
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by simp
  rw [h2]
  simp only [Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), Real.rpow_inv_natCast_pow hnn two_ne_zero]

theorem canonical_ambient_radial_family
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (c rho : ℝ) (hc : c = d.a ∨ c = -d.a) (hrho : 0 < rho)
    (hsep : rho < 2 * |d.a| ∨ d.a = 0)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain) :
  let sigma : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
  let Q : X3 → ℝ := fun x => (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2
  let B : Set X3 := {x | 0 < Q x ∧ Q x < rho ^ 2}
  ∃ H : Lp (Lp CValue 2 sigma) 2 (volume : Measure ℝ),
    (∀ᵐ R ∂(volume : Measure ℝ),
      ((((H : ℝ → Lp CValue 2 sigma) R) :
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) =ᵐ[sigma]
        (fun omega => if 0 < R ∧ R < rho then
          R • (((u : Carrier muX) : X3 → CValue) (fun j : Fin 3 =>
            (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j))
        else 0))) ∧
    Integrable (fun R => ‖(H : ℝ → Lp CValue 2 sigma) R‖ ^ 2)
      (volume : Measure ℝ) ∧
    Integrable (fun x => ‖(((u : Carrier muX) : X3 → CValue) x)‖ ^ 2)
      (muX.restrict B) ∧
    ‖H‖ ^ 2 = (∫ x in B, ‖(((u : Carrier muX) : X3 → CValue) x)‖ ^ 2 ∂muX) ∧
    ‖H‖ ≤ ‖(u : Carrier muX)‖ ∧
    (∀ H' : Lp (Lp CValue 2 sigma) 2 (volume : Measure ℝ),
      (∀ᵐ R ∂(volume : Measure ℝ),
      ((((H' : ℝ → Lp CValue 2 sigma) R) :
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) =ᵐ[sigma]
        (fun omega => if 0 < R ∧ R < rho then
          R • (((u : Carrier muX) : X3 → CValue) (fun j : Fin 3 =>
            (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j))
        else 0))) →
      H' = H) ∧
    (∀ (r0 : ℝ), 0 < r0 → r0 < rho →
      ∀ S : Lp (Lp CValue 2 sigma) 2 (volume : Measure ℝ),
      (∀ᵐ R ∂(volume : Measure ℝ),
      ((((S : ℝ → Lp CValue 2 sigma) R) :
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) =ᵐ[sigma]
        (fun omega => if r0 < R ∧ R < rho then
          R • (((u : Carrier muX) : X3 → CValue) (fun j : Fin 3 =>
            (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j))
        else 0))) →
      ∀ᵐ R ∂(volume : Measure ℝ),
        (S : ℝ → Lp CValue 2 sigma) R =
          if r0 < R ∧ R < rho then (H : ℝ → Lp CValue 2 sigma) R else 0) := by
  intro sigma Q B
  -- the explicit product field of accepted 909, at the identical telescope
  let F : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue :=
    fun z => if 0 < z.1 ∧ z.1 < rho then
      z.1 • (((u : Carrier muX) : X3 → CValue) (fun j : Fin 3 =>
        (if j = 0 then c else 0) + z.1 * (z.2 : EuclideanSpace ℝ (Fin 3)) j))
    else 0
  have hW : MemLp F 2 ((volume : Measure ℝ).prod sigma) ∧
      (∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂((volume : Measure ℝ).prod sigma)) =
        ∫⁻ x in B, ENNReal.ofReal (‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2) ∂muX :=
    Input2WholeBallAmbientPolar229.whole_ball_polar_memLp_and_lintegral c rho hrho
      (u : Carrier muX)
  obtain ⟨hmem, hlint⟩ := hW
  -- structural instances of the verified R1 `curryIso_of` (as in accepted 898)
  haveI : SigmaFinite sigma := inferInstance
  haveI : MeasurableSpace.CountablyGenerated (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    inferInstance
  haveI : SecondCountableTopology CValue := inferInstance
  obtain ⟨C, hC⟩ : KWSeamm280.CurryIso sigma CValue := KWCurryIso292.curryIso_of
  obtain ⟨H, hHdef⟩ : ∃ H : Lp (Lp CValue 2 sigma) 2 (volume : Measure ℝ),
      H = C (hmem.toLp F) := ⟨_, rfl⟩
  -- (1) full-ball nested a.e. field law: fibre law of `C` + product-to-nested transfer
  have hlaw : ∀ᵐ R ∂(volume : Measure ℝ),
      ((((H : ℝ → Lp CValue 2 sigma) R) :
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) =ᵐ[sigma]
        (fun omega => if 0 < R ∧ R < rho then
          R • (((u : Carrier muX) : X3 → CValue) (fun j : Fin 3 =>
            (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j))
        else 0)) := by
    rw [hHdef]
    filter_upwards [hC (hmem.toLp F), Measure.ae_ae_of_ae_prod hmem.coeFn_toLp] with R h1 h2
    exact h1.trans h2
  -- (2) genuine radial and spatial squared-norm integrability
  have hintR : Integrable (fun R => ‖(H : ℝ → Lp CValue 2 sigma) R‖ ^ 2)
      (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).1 (Lp.memLp H)
  have hintU : Integrable (fun x => ‖(((u : Carrier muX) : X3 → CValue) x)‖ ^ 2) muX :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u : Carrier muX))).1
      (Lp.memLp (u : Carrier muX))
  have hintB : Integrable (fun x => ‖(((u : Carrier muX) : X3 → CValue) x)‖ ^ 2)
      (muX.restrict B) :=
    hintU.restrict
  -- (3) exact half-ball norm: isometry, canonical representative, 909's extended identity
  have hnorm : ‖H‖ ^ 2 = (∫ x in B, ‖(((u : Carrier muX) : X3 → CValue) x)‖ ^ 2 ∂muX) := by
    have hFint : Integrable (fun z => ‖F z‖ ^ 2) ((volume : Measure ℝ).prod sigma) :=
      (memLp_two_iff_integrable_sq_norm hmem.1).1 hmem
    have hcongr : (fun z => ‖((hmem.toLp F : Lp CValue 2 ((volume : Measure ℝ).prod sigma)) :
        ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → CValue) z‖ ^ 2)
        =ᵐ[(volume : Measure ℝ).prod sigma] (fun z => ‖F z‖ ^ 2) := by
      filter_upwards [hmem.coeFn_toLp] with z hz
      rw [hz]
    rw [hHdef, LinearIsometry.norm_map, l2_norm_sq_eq_integral (hmem.toLp F),
      integral_congr_ae hcongr,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        hFint.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        hintB.aestronglyMeasurable,
      hlint]
  -- (4) ambient contraction from nonnegative norms
  have hle : ‖H‖ ≤ ‖(u : Carrier muX)‖ := by
    have hsq : ‖H‖ ^ 2 ≤ ‖(u : Carrier muX)‖ ^ 2 := by
      rw [hnorm, l2_norm_sq_eq_integral (u : Carrier muX)]
      exact setIntegral_le_integral hintU (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    nlinarith [norm_nonneg H, norm_nonneg (u : Carrier muX)]
  refine ⟨H, hlaw, hintR, hintB, hnorm, hle, ?_, ?_⟩
  -- (5) uniqueness as an `Lp` class: angular then radial `Lp.ext`
  · intro H' hH'
    apply Lp.ext
    filter_upwards [hH', hlaw] with R h1 h2
    exact Lp.ext (h1.trans h2.symm)
  -- (6) comparison of any annular `S` with the indicator restriction of `H`
  · intro r0 hr0 _hr0rho S hS
    filter_upwards [hS, hlaw] with R h1 h2
    by_cases hR : r0 < R ∧ R < rho
    · have h0 : 0 < R ∧ R < rho := ⟨hr0.trans hR.1, hR.2⟩
      rw [if_pos hR]
      apply Lp.ext
      filter_upwards [h1, h2] with omega a b
      simp only [a, b, if_pos hR, if_pos h0]
    · rw [if_neg hR]
      apply Lp.ext
      filter_upwards [h1, Lp.coeFn_zero CValue 2 sigma] with omega a b
      simp only [a, b, if_neg hR, Pi.zero_apply]
end Input2CanonicalAmbientRadial229
