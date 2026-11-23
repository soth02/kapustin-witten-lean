import A3PhysicalIntegrals
import A3PhysicalSmoothLocal

noncomputable section
namespace KWA3PhysicalTestEquation
open KWMinimumTarget KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWStaticKWAlgebra KWStaticKWReconstruction KWOperatorConjugation
open KWA3PhysicalWeakRows KWA3PhysicalWeakField KWA3SmoothCoreTools KWA3CoreIBP
open KWA3PhysicalIntegrals KWA3PhysicalSmoothLocal KWA3EnergyCarrier
open KWA3NonlinearSetup KWA3GraphContraction KWA3PhysicalWeakEquation
open MeasureTheory Set Filter

/-- Each actual physical polynomial row is L1 on interior compact sets,
independently of any equation or inverse-operator assumption. -/
theorem actual_componentRows_local_integrable (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (B : Correction) (hB : SmoothCorrection B)
    (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ halfSpace) (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => componentRows B (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) p r k) (halfSpaceMeasure.restrict K) := by
  letI := compact_finite K hK
  apply componentRows_integrable
  · intro j i k
    exact smooth_coefficient_local_memLp B hB K hK hKH (j,i,k)
  · intro j i k
    exact physical_value_local_memLp d s hg nu hnu X K hK (j,i,k)
  · intro j i k
    exact ⟨smooth_derivative_local_integrable B hB K hK hKH j (0,i,k),
      smooth_derivative_local_integrable B hB K hK hKH j (1,i,k)⟩
  · intro j i k l
    exact MemLp.integrable (by norm_num)
      (physical_derivative_local_memLp d s hg nu hnu X K hK j (i,k,l))

/-- Compact smooth test multiplication is integrable without assuming a row vanishes. -/
theorem actual_test_row_integrable (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (B : Correction) (hB : SmoothCorrection B) (f : Point → ℝ) (hf : scalarTest f)
    (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => f p * componentRows B (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) p r k) halfSpaceMeasure := by
  have hi := actual_componentRows_local_integrable d s hg nu hnu X B hB
    (tsupport f) hf.2.1 hf.2.2 r k
  have hb : ∃ C, ∀ p, ‖f p‖ ≤ C := by
    obtain ⟨C,hC⟩ := hf.2.1.exists_bound_of_continuousOn hf.1.continuous.continuousOn
    refine ⟨max C 0,?_⟩
    intro p
    by_cases hp : p ∈ tsupport f
    · exact (hC p hp).trans (le_max_left _ _)
    · rw [image_eq_zero_of_nmem_tsupport hp,norm_zero]
      exact le_max_right _ _
  have hit := hi.bdd_mul hf.1.continuous.aestronglyMeasurable hb
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hit
  intro p hp
  by_contra hn
  exact hp (by change f p * _ = 0; rw [image_eq_zero_of_nmem_tsupport hn,zero_mul])

/-- The completed graph equation gives genuine compact-test equations for
all seven KW rows and the affine gauge; integrability is proved beforehand.
The correction derivatives remain the certified weak derivative slots. -/
theorem graph_equation_test_rows
    {d : Data} {hs : ScalarSmooth d} {s : Amplitude} {nu K Cf Ci : ℝ}
    (P : RealizedData d hs s nu K Cf Ci) (hg : ValidGeometry d s)
    (hnu : 0 ≤ nu) (hB : SmoothCorrection (approximation d s))
    (X : EnergyCarrier nu) (hX : GraphEquation P X)
    (f : Point → ℝ) (hf : scalarTest f) (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => f p * componentRows (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) p r k) halfSpaceMeasure ∧
    (∫ p, f p * componentRows (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) p r k ∂halfSpaceMeasure) = 0 := by
  refine ⟨actual_test_row_integrable d s hg nu hnu X _ hB f hf r k,?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards [(graph_equation_physical_rows P hg hnu X hX).2] with p hp
  simp only [hp r k,mul_zero,Pi.zero_apply]

end KWA3PhysicalTestEquation


