import WeakCliffordTestLimit
import A3SmoothWeakIdentification

/-! The actual weak rows imply an almost-everywhere equation for the
supplied weak derivative slots, without assuming a smooth representative. -/
noncomputable section
set_option autoImplicit false
namespace KWActualPrincipalAE
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3ConstantPrincipalRows KWA3SmoothWeakIdentification
open KWA3SmoothCoreTools KWWeakClifford KWActualWeakForce MeasureTheory Set Filter
open scoped ENNReal

theorem entry_principal_memLp (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (K : Set Point) (hK : IsCompact K) :
    MemLp (fun p=>principalVec (weakGradient (physicalWeakDerivative d s nu hnu X) p))
      2 (halfSpaceMeasure.restrict K) := by
  exact memLp_finset_sum Finset.univ fun i _=>
    (axisMap i).comp_memLp' (entry_gradient_memLp d s nu hnu X he K hK i)

theorem entry_residual_row_memLp (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (K : Set Point) (hK : IsCompact K) (hKH : K⊆halfSpace) (r : Fin 8) (k : Fin 3) :
    MemLp (fun p=>constantPrincipalExpression (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) p r k) 2 (halfSpaceMeasure.restrict K) := by
  have hi := (entry_principal_memLp d s nu hnu X he K hK).sub
    (entry_force_memLp d s nu hnu X he K hK hKH)
  have hc := (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 8×Fin 3=>ℝ) (r,k)).comp_memLp' hi
  have hid (p : Point) :
      principalVec (weakGradient (physicalWeakDerivative d s nu hnu X) p)-
        actualForce (approximation d s) (physicalField d s nu X) p=
      rowsPack (constantPrincipalExpression (approximation d s) (physicalField d s nu X)
        (physicalWeakDerivative d s nu hnu X) p) := by
    rw [actualForce_decomposition]
    abel
  simpa only [Function.comp_def,PiLp.proj_apply,Pi.sub_apply,hid,rowsPack] using hc

/-- The original 24 scalar test equations determine their locally L2
residuals almost everywhere on the actual half-space measure. -/
theorem entry_residual_eq_zero_ae (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X) :
    ∀ᵐp ∂halfSpaceMeasure,∀r : Fin 8,∀k : Fin 3,
      constantPrincipalExpression (approximation d s) (physicalField d s nu X)
        (physicalWeakDerivative d s nu hnu X) p r k=0 := by
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro k
  apply scalar_tests_separate
  · apply (locallyIntegrableOn_iff halfSpace_open.isLocallyClosed).mpr
    intro K hKH hK
    have hm : halfSpaceMeasure K<⊤ :=
      lt_of_le_of_lt (Measure.restrict_apply_le halfSpace K) hK.measure_lt_top
    letI : IsFiniteMeasure (halfSpaceMeasure.restrict K) := isFiniteMeasure_restrict.mpr hm.ne
    exact MemLp.integrable (by norm_num)
      (entry_residual_row_memLp d s nu hnu X he K hK hKH r k)
  · intro f hf
    exact (he.2.2.2.2.2.2 f hf r k).2

/-- This is an equation for the actual weak gradient, not a totalized
classical derivative of a rough field. -/
theorem actual_principal_eq_force_ae (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X) :
    (fun p=>principalVec (weakGradient (physicalWeakDerivative d s nu hnu X) p))
      =ᵐ[halfSpaceMeasure] actualForce (approximation d s) (physicalField d s nu X) := by
  filter_upwards [entry_residual_eq_zero_ae d s nu hnu X he] with p hp
  rw [actualForce_decomposition]
  have hz : rowsPack (constantPrincipalExpression (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) p)=0 := by
    ext ⟨r,k⟩
    exact hp r k
  rw [hz,sub_zero]

end KWActualPrincipalAE
