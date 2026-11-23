import A3WeakResidualLimit
import A3SmoothWeakIdentification
import A3PhysicalTestEquation
import A2CompletedForcing
import A3ApproximationSmooth
import A3EuclideanInteriorEntry

noncomputable section
namespace KWA3UniversalWeakRows
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWA3EnergyCarrier KWA3OutputL2
open KWA3CompletedEquation KWA3WeakResidualLimit KWA3SmoothWeakIdentification
open KWA3PhysicalWeakField KWA3PhysicalWeakRows KWA3PhysicalWeakEquation
open KWA3NormalizedWeakEquation KWA3PhysicalTestEquation KWA3ApproximationSmooth
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Universal043 weak solutions satisfy the literal completed expression.
The inputs are actual coefficient maps; no inverse or graph equation occurs. -/
theorem weak_solution_completed_expression_ae (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ)
    (hB : SmoothCorrection (approximation d s))
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (X : EnergyCarrier nu) (hX : WeakSolution d nu s X) :
    (fun p => completedExpression d s nu X p) =ᵐ[halfSpaceMeasure] 0 := by
  have hz (r : Fin 8) (k : Fin 3) :
      (fun p => completedExpression d s nu X p (r,k)) =ᵐ[halfSpaceMeasure] 0 :=
    scalar_tests_separate _
      (completed_expression_locally_integrable d hs s hg nu D hD Q hQ F hF X r k)
      (fun f hf => (weak_solution_completed_tests d hs s hg nu hB
        D hD Q hQ F hF X hX f hf r k).2)
  have hall : ∀ᵐ p ∂halfSpaceMeasure, ∀ r : Fin 8, ∀ k : Fin 3,
      completedExpression d s nu X p (r,k) = 0 :=
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun k => hz r k))
  filter_upwards [hall] with p hp
  ext a
  exact hp a.1 a.2

theorem weak_solution_physical_rows (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu)
    (hB : SmoothCorrection (approximation d s))
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (X : EnergyCarrier nu) (hX : WeakSolution d nu s X) :
    KWA3WeakProduct.HasWeakDerivatives (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) ∧
    (∀ᵐ p ∂halfSpaceMeasure, ∀ r : Fin 8, ∀ k : Fin 3,
      componentRows (approximation d s) (physicalField d s nu X)
        (physicalWeakDerivative d s nu hnu X) p r k = 0) := by
  refine ⟨physicalField_weak_derivatives d s hg nu hnu X,?_⟩
  have hz := weak_solution_completed_expression_ae d hs s hg nu hB D hD Q hQ F hF X hX
  have hz' : ∀ᵐ p ∂halfSpaceMeasure,
      weakExpression d s nu (KWA3WeakValue.valueField nu X) X.val p = 0 := hz
  filter_upwards [normalized_zero_implies_physical_zero d s hg nu hnu X hz'] with p hp
  rw [physicalWeakRows_components] at hp
  intro r k
  exact congrFun (congrFun hp r) k

theorem weak_solution_physical_tests (d : Data) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu)
    (hB : SmoothCorrection (approximation d s))
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (hD : KWA3CarrierDifference.CoreRestriction d s nu D)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : KWA2CompletedQuadratic.CoreRestriction d s nu Q)
    (F : OutputL2) (hF : RepresentsOutput (residual d nu s 0) F)
    (X : EnergyCarrier nu) (hX : WeakSolution d nu s X)
    (f : Point → ℝ) (hf : scalarTest f) (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => f p * componentRows (approximation d s)
      (physicalField d s nu X) (physicalWeakDerivative d s nu hnu X) p r k) halfSpaceMeasure ∧
    (∫ p, f p * componentRows (approximation d s) (physicalField d s nu X)
      (physicalWeakDerivative d s nu hnu X) p r k ∂halfSpaceMeasure) = 0 := by
  refine ⟨actual_test_row_integrable d s hg nu hnu X _ hB f hf r k,?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards [(weak_solution_physical_rows d hs s hg nu hnu hB D hD Q hQ F hF X hX).2]
    with p hp
  simp only [hp r k,mul_zero,Pi.zero_apply]

/-- The actual perturbation, quadratic and forcing maps are constructed
without an inverse. The radius precedes the bend and every candidate solution. -/
theorem small_actual_weak_solution_physical_rows (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0 ≤ nu) (hb1 : 1 < beta) (hb2 : beta < 2) (hgap : 3/2+nu < beta) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ X : EnergyCarrier nu, WeakSolution d nu s X →
        KWA3WeakProduct.HasWeakDerivatives (physicalField d s nu X)
          (physicalWeakDerivative d s nu hnu X) ∧
        (∀ᵐ p ∂halfSpaceMeasure, ∀ r : Fin 8, ∀ k : Fin 3,
          componentRows (approximation d s) (physicalField d s nu X)
            (physicalWeakDerivative d s nu hnu X) p r k = 0) := by
  obtain ⟨rg,hrg,hg⟩ := small_geometry_and_approximation_smooth d hd hI.base.smooth
  obtain ⟨Cd,hCd,rd,hrd,hD⟩ :=
    KWA3CarrierDifference.completed_carrier_difference d hd hI.base
  obtain ⟨Cq,hCq,rq,hrq,hQ⟩ := KWA2CompletedQuadratic.completed_quadratic d hd
  obtain ⟨Cf,hCf,rf,hrf,hF⟩ :=
    KWA2CompletedForcing.completed_forcing d hd beta nu hI hnu hb1 hb2 hgap
  let rho := min rg (min rd (min rq rf))
  have hrho : 0 < rho := lt_min hrg (lt_min hrd (lt_min hrq hrf))
  refine ⟨rho,hrho,?_⟩
  intro s hs X hX
  have hsg : amplitudeSize s < rg := hs.trans_le (min_le_left _ _)
  have hsr : amplitudeSize s ≤ min rd (min rq rf) :=
    hs.le.trans (min_le_right _ _)
  obtain ⟨hgeom,hB⟩ := hg s hsg
  obtain ⟨D,_hDb,hDcore,_hDu⟩ := hD s (hsr.trans (min_le_left _ _)) nu hnu
  have hsrest := hsr.trans (min_le_right _ _)
  obtain ⟨Q,_hQb,hQcore,_hQlip⟩ := hQ s (hsrest.trans (min_le_left _ _)) nu hnu
  obtain ⟨F,hFrep,_hFb⟩ := hF s (hsrest.trans (min_le_right _ _))
  exact weak_solution_physical_rows d hI.base.smooth s hgeom nu hnu hB D hDcore Q hQcore F hFrep X hX

/-- Every weak solution in the original043 sense has the same concrete
Euclidean interior entry data as the constructed graph branch. This is an
interface theorem, not the classical smoothing lemma or a REG certificate. -/
theorem small_actual_weak_solution_euclidean_entry (d : Data) (hd : ValidData d)
    (beta nu : ℝ) (hI : KWPackagedScalarImport.I0 d beta)
    (hnu : 0 ≤ nu) (hb1 : 1 < beta) (hb2 : beta < 2) (hgap : 3/2+nu < beta) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ X : EnergyCarrier nu, WeakSolution d nu s X →
        KWA3EuclideanInteriorEntry.EuclideanEntry d s nu hnu X := by
  obtain ⟨rw,hrw,hw⟩ := small_actual_weak_solution_physical_rows d hd beta nu hI hnu hb1 hb2 hgap
  obtain ⟨rg,hrg,hg⟩ := small_geometry_and_approximation_smooth d hd hI.base.smooth
  obtain ⟨rc,hrc,hc⟩ := KWA3PhysicalCoefficientData.small_actual_coefficient_source_smooth d hd hI.base.smooth
  let rho := min rw (min rg rc)
  refine ⟨rho,lt_min hrw (lt_min hrg hrc),?_⟩
  intro s hs X hX
  have hsw : amplitudeSize s < rw := hs.trans_le (min_le_left _ _)
  have hsrest : amplitudeSize s < min rg rc := hs.trans_le (min_le_right _ _)
  obtain ⟨hgeo,hB⟩ := hg s (hsrest.trans_le (min_le_left _ _))
  obtain ⟨hV,he⟩ := hc s (hsrest.trans_le (min_le_right _ _))
  obtain ⟨hdv,hrows⟩ := hw s hsw X hX
  have hentry : KWA3PhysicalInteriorEntry.InteriorEntry d s nu hnu X := by
    refine ⟨hB,hdv,
      fun K hK => KWA3PhysicalLocalL4.physicalField_local_memLp d s hgeo nu hnu X K hK,
      fun K hK i a => physical_derivative_local_memLp d s hgeo nu hnu X K hK i a,
      fun p hp eta heta => KWA3PhysicalLocalSmallness.exists_small_interior_ball d s hgeo nu hnu X p hp eta heta,?_⟩
    intro f hf r k
    refine ⟨actual_test_row_integrable d s hgeo nu hnu X _ hB f hf r k,?_⟩
    apply integral_eq_zero_of_ae
    filter_upwards [hrows] with p hp
    simp only [hp r k,mul_zero,Pi.zero_apply]
  exact KWA3EuclideanInteriorEntry.euclidean_entry_of_interior_entry d s hgeo nu hnu X hentry hV he

end KWA3UniversalWeakRows
