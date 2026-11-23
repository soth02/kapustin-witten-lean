import CAngularCoreShellBridge

/-! # Ninth batch, helper A: integration by parts for the smooth core shell

For smooth compactly supported `F ψ : SpatialPoint → ℝ` and the full product Lebesgue `volume` on
`SpatialPoint = Fin 3 → ℝ`,

    ∫ ∂ⱼF · ψ = - ∫ F · ∂ⱼψ,

where `∂ⱼ = spatialCoordDeriv · · j` is the literal coordinate-line derivative.  The coordinate
derivative is identified with the line derivative in the direction `e_j = Pi.single j 1`
(`HasLineDerivAt`), and Mathlib's Haar-measure integration by parts
`integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable` (bilinear form `B = mul ℝ ℝ`) is
applied; all three product-integrability hypotheses come from continuity and compact support.  The
specialisation `coreShell_integration_by_parts` uses the accepted global smoothness
(`coreShell_contDiff`, needs `0 < R`) and compact support of the actual core shell.  No null limit,
pairing convergence or test separation is claimed here. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularNullLimit

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWRegularityImports
open KWAngularCoreShell
open scoped ContDiff ENNReal Classical

variable {v : SliceCorrection}

/-! ## The coordinate line derivative as a line derivative -/

/-- Along the `j`-th coordinate line the point moves with velocity `e_j`. -/
theorem hasDerivAt_update (q : SpatialPoint) (j : Fin 3) (c : ℝ) :
    HasDerivAt (fun t : ℝ => Function.update q j t) (Pi.single j (1:ℝ)) c := by
  refine hasDerivAt_pi.2 (fun i => ?_)
  by_cases hij : i = j
  · subst hij
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id' c
  · simp only [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
    exact hasDerivAt_const c _

/-- For a differentiable function the coordinate derivative is the differential applied to `e_j`. -/
theorem spatialCoordDeriv_eq_fderiv {F : SpatialPoint → ℝ} {q : SpatialPoint}
    (hF : DifferentiableAt ℝ F q) (j : Fin 3) :
    spatialCoordDeriv F q j = fderiv ℝ F q (Pi.single j 1) := by
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (q j) (hasDerivAt_update q j (q j))
    (Function.update_eq_self j q).symm
  unfold spatialCoordDeriv
  exact h.deriv

theorem hasLineDerivAt_spatialCoordDeriv {F : SpatialPoint → ℝ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (q : SpatialPoint) (j : Fin 3) :
    HasLineDerivAt ℝ F (spatialCoordDeriv F q j) q (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ F q := hF.differentiable (by simp) q
  rw [spatialCoordDeriv_eq_fderiv hd]
  exact hd.hasFDerivAt.hasLineDerivAt _

theorem spatialCoordDeriv_fun_eq {F : SpatialPoint → ℝ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (j : Fin 3) :
    (fun q => spatialCoordDeriv F q j) = fun q => fderiv ℝ F q (Pi.single j 1) :=
  funext fun q => spatialCoordDeriv_eq_fderiv (hF.differentiable (by simp) q) j

theorem continuous_spatialCoordDeriv {F : SpatialPoint → ℝ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (j : Fin 3) : Continuous (fun q => spatialCoordDeriv F q j) := by
  rw [spatialCoordDeriv_fun_eq hF j]
  exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_spatialCoordDeriv {F : SpatialPoint → ℝ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hFc : HasCompactSupport F) (j : Fin 3) :
    HasCompactSupport (fun q => spatialCoordDeriv F q j) := by
  rw [spatialCoordDeriv_fun_eq hF j]
  exact hFc.fderiv_apply (𝕜 := ℝ) (Pi.single j 1)

/-! ## Integration by parts on the full product Lebesgue volume -/

/-- **Integration by parts** for smooth compactly supported functions on the physical carrier:
`∫ ∂ⱼF · ψ = - ∫ F · ∂ⱼψ` (full `volume`, Haar on `Fin 3 → ℝ`). -/
theorem integral_spatialCoordDeriv_mul {F ψ : SpatialPoint → ℝ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) (j : Fin 3) :
    ∫ q, spatialCoordDeriv F q j * ψ q ∂(volume : Measure SpatialPoint)
      = - ∫ q, F q * spatialCoordDeriv ψ q j ∂(volume : Measure SpatialPoint) := by
  haveI : IsAddHaarMeasure (volume : Measure SpatialPoint) := isAddHaarMeasure_volume_pi (Fin 3)
  have hF' : Continuous (fun q => spatialCoordDeriv F q j) := continuous_spatialCoordDeriv hF j
  have hψ' : Continuous (fun q => spatialCoordDeriv ψ q j) := continuous_spatialCoordDeriv hψ j
  have hF'c := hasCompactSupport_spatialCoordDeriv hF hFc j
  have hψ'c := hasCompactSupport_spatialCoordDeriv hψ hψc j
  have h1 : Integrable (fun q => spatialCoordDeriv F q j * ψ q) (volume : Measure SpatialPoint) :=
    (hF'.mul hψ.continuous).integrable_of_hasCompactSupport hF'c.mul_right
  have h2 : Integrable (fun q => F q * spatialCoordDeriv ψ q j) (volume : Measure SpatialPoint) :=
    (hF.continuous.mul hψ').integrable_of_hasCompactSupport hψ'c.mul_left
  have h3 : Integrable (fun q => F q * ψ q) (volume : Measure SpatialPoint) :=
    (hF.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hFc.mul_right
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure SpatialPoint)) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := F) (f' := fun q => spatialCoordDeriv F q j) (g := ψ)
    (g' := fun q => spatialCoordDeriv ψ q j) (v := Pi.single j 1)
    (by simpa only [ContinuousLinearMap.mul_apply'] using h1)
    (by simpa only [ContinuousLinearMap.mul_apply'] using h2)
    (by simpa only [ContinuousLinearMap.mul_apply'] using h3)
    (fun q => hasLineDerivAt_spatialCoordDeriv hF q j)
    (fun q => hasLineDerivAt_spatialCoordDeriv hψ q j)
  simp only [ContinuousLinearMap.mul_apply'] at key
  rw [key, neg_neg]

/-- **Integration by parts for the actual core shell** `F = coreShell v R s`, every slot, every
positive sampling radius, every smooth compactly supported test `ψ`. -/
theorem coreShell_integration_by_parts (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) (j : Fin 3)
    {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ q, spatialCoordDeriv (coreShell v R s) q j * ψ q ∂(volume : Measure SpatialPoint)
      = - ∫ q, coreShell v R s q * spatialCoordDeriv ψ q j ∂(volume : Measure SpatialPoint) :=
  integral_spatialCoordDeriv_mul (coreShell_contDiff hv hR s) (coreShell_hasCompactSupport R s)
    hψ hψc j

end KWAngularNullLimit

#print axioms KWAngularNullLimit.hasLineDerivAt_spatialCoordDeriv
#print axioms KWAngularNullLimit.continuous_spatialCoordDeriv
#print axioms KWAngularNullLimit.hasCompactSupport_spatialCoordDeriv
#print axioms KWAngularNullLimit.integral_spatialCoordDeriv_mul
#print axioms KWAngularNullLimit.coreShell_integration_by_parts
