import CompactCurrentCalculus890
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory
open scoped ContDiff Topology ENNReal
namespace CompactCurrentCalculus890

theorem coord_weighted_product (eta g : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (he : DifferentiableAt ℝ eta z) (hg : DifferentiableAt ℝ g z) :
    spatialCoordDeriv (fun q => (eta q)^2 * g q) z j =
      (eta z)^2 * spatialCoordDeriv g z j +
      2 * (eta z * spatialCoordDeriv eta z j * g z) := by
  have H := ((KerRealPotentialLeibniz874.coordinate_hasDerivAt eta j z he).pow 2).mul
    (KerRealPotentialLeibniz874.coordinate_hasDerivAt g j z hg)
  have H' := H.deriv
  simp only [Function.update_eq_self] at H'
  change spatialCoordDeriv (fun q => (eta q)^2 * g q) z j = _ at H'
  rw [H']
  ring

/-- A single-coordinate compact integration theorem, before any KW substitution. -/
theorem coordinate_current_identity (eta g : SpatialPoint → ℝ)
    (heta : ContDiff ℝ (∞ : WithTop ℕ∞) eta)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (hc : HasCompactSupport eta) (hh : tsupport eta ⊆ spatialH) (j : Fin 3) :
    Integrable (fun z => (eta z)^2 * spatialCoordDeriv g z j) spatialMeasure ∧
    Integrable (fun z => eta z * spatialCoordDeriv eta z j * g z) spatialMeasure ∧
    (∫ z, (eta z)^2 * spatialCoordDeriv g z j ∂spatialMeasure) =
      -2 * ∫ z, eta z * spatialCoordDeriv eta z j * g z ∂spatialMeasure := by
  let J : SpatialPoint → ℝ := fun z => (eta z)^2 * g z
  let B : SpatialPoint → ℝ := fun z => eta z * spatialCoordDeriv eta z j * g z
  have hJs : tsupport J ⊆ tsupport eta := by
    apply closure_minimal _ isClosed_closure
    intro z hz
    apply subset_tsupport eta
    intro he
    exact hz (by simp [J, he])
  have hJc : HasCompactSupport J := hc.mono' ((subset_tsupport J).trans hJs)
  have hJ : ContDiff ℝ (∞ : WithTop ℕ∞) J := by
    simpa only [J, pow_two, mul_assoc] using
      cutoff_mul_smooth eta (fun z => eta z * g z) heta (heta.contDiffOn.mul hg) hh
  have hB : ContDiff ℝ (∞ : WithTop ℕ∞) B := by
    simpa only [B, mul_assoc] using
      cutoff_mul_smooth eta (fun z => spatialCoordDeriv eta z j * g z) heta
        ((coord_smooth eta heta.contDiffOn j).mul hg) hh
  have hBc : HasCompactSupport B := by
    apply hc.mono'
    intro z hz
    exact subset_tsupport eta (fun he => hz (by simp [B, he]))
  have hBi : Integrable B volume := hB.continuous.integrable_of_hasCompactSupport hBc
  obtain ⟨hDi, hDz⟩ := compact_derivative_integral J hJ hJc j
  have heq (z : SpatialPoint) :
      (eta z)^2 * spatialCoordDeriv g z j =
        fderiv ℝ J z (Pi.single j 1) - 2 * B z := by
    by_cases hz : z ∈ tsupport eta
    · have hgd := (hg.contDiffAt
        (KerRealNestedOperatorCompletion880.spatialH_open.mem_nhds (hh hz))).differentiableAt
          (by simp)
      have H := coord_weighted_product eta g z j (heta.differentiable (by simp) z) hgd
      rw [coord_eq_fderiv J z j (hJ.differentiable (by simp) z)] at H
      dsimp only [J, B] at *
      linarith only [H]
    · have he : eta z = 0 := image_eq_zero_of_nmem_tsupport hz
      have hJz : z ∉ tsupport J := fun h => hz (hJs h)
      simp [he, B, fderiv_of_not_mem_tsupport ℝ hJz]
  have hAi : Integrable (fun z => (eta z)^2 * spatialCoordDeriv g z j) volume :=
    (hDi.sub (hBi.const_mul 2)).congr (Filter.Eventually.of_forall (fun z => (heq z).symm))
  have hfull : (∫ z, (eta z)^2 * spatialCoordDeriv g z j) = -2 * ∫ z, B z := by
    simp_rw [heq]
    rw [integral_sub hDi (hBi.const_mul 2), integral_const_mul, hDz]
    ring
  refine ⟨hAi.restrict, hBi.restrict, ?_⟩
  change (∫ z in spatialH, (eta z)^2 * spatialCoordDeriv g z j) =
    -2 * ∫ z in spatialH, B z
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by
        have he : eta z = 0 := image_eq_zero_of_nmem_tsupport (fun h => hz (hh h))
        simp [he]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by
        have he : eta z = 0 := image_eq_zero_of_nmem_tsupport (fun h => hz (hh h))
        simp [B, he])]
  exact hfull

end CompactCurrentCalculus890
