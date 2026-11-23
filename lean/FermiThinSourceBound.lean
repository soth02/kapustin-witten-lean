import FermiCoreEstimate
import FermiThinCoreBounds

set_option autoImplicit false

/-! Actual nonzero-bend Cartesian source bound in the thin part of each core.
Every geometric/scalar cancellation is instantiated. The only extra scalar
input is the named ThinScalarJets predicate; no source estimate is assumed.
This pointwise theorem does not integrate the majorant or cover transitions. -/
noncomputable section
namespace KWTargetFermiThinSourceBound
open KWTargetPerturbation KWTargetApproximation KWTargetSource KWTargetEnergy
open KWTargetFermiCoreGeometry KWTargetFermiCoreEstimate KWMinimumTarget
open KWTargetScalarResidualInput KWTargetOrdinaryRates KWTargetOrdinaryBound KWTargetFermiResidualProfile
open KWTargetFermiThinCoreBounds

/-- A finite sum-of-squares bound using all 21 actual profile components. -/
theorem profile_density_bound (d : Data) (p : Point) (epsilon B : ℝ)
    (h : ∀row:Fin 7, ∀k:Fin 3, |profile d p row k|≤B) :
    profileDensity d epsilon p≤21*((weight epsilon (p 3))⁻¹)^2*B^2 := by
  have he : ∀row:Fin 7, ∀k:Fin 3,
      ((weight epsilon (p 3))⁻¹*profile d p row k)^2≤
        ((weight epsilon (p 3))⁻¹)^2*B^2 := by
    intro row k
    have hh := pow_le_pow_left₀ (abs_nonneg (profile d p row k)) (h row k) 2
    rw [sq_abs] at hh
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  unfold profileDensity sourceDensity weightedSource
  calc
    _ ≤ ∑row:Fin 7, ∑k:Fin 3, ((weight epsilon (p 3))⁻¹)^2*B^2 :=
      Finset.sum_le_sum (fun row _ => Finset.sum_le_sum (fun k _ => he row k))
    _ = _ := by simp; ring

/-- The constants and radius precede all amplitudes, points and weights.
This is the source of the literal approximation at the physical image point,
bounded through the actual thin scalar input, not a presumed error estimate. -/
theorem small_bend_thin_source_bound (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) (beta : ℝ) (hb : 0<beta)
    (hThin : ThinScalarJets d beta) :
    ∃ L:ℝ, 0≤L ∧ ∃rho:ℝ, 0<rho ∧ ∃c:ℝ, 0<c ∧ c≤1/4 ∧
      ∀s:Amplitude, amplitudeSize s<rho → ValidGeometry d s ∧
      ∀j:Fin 2, ∀q:BoundaryPoint, q∈core d j → ∀y:ℝ, 0<y → y<d.Y →
      y<c*rootDistance d q → ∀epsilon:ℝ,
      sourceDensity (weightedSource epsilon (approximationSource d s))
        (collarMap d s (extendPoint q y))≤
      L*(amplitudeSize s)^2*((weight epsilon y)⁻¹)^2*
        (y/(rootDistance d q)^2+y^(beta-1)/(rootDistance d q)^beta)^2 := by
  obtain ⟨C,hC,rho,hrho,hsource⟩ := small_bend_density_bound d hd hs hS1
  obtain ⟨c,hc,hc1,K,hK,hprofile⟩ := thin_profile_bound d beta hb hThin
  refine ⟨21*C^2*K^2,by positivity,rho,hrho,c,hc,hc1,?_⟩
  intro s hsize
  obtain ⟨hg,hbound⟩ := hsource s hsize
  refine ⟨hg,?_⟩
  intro j q hcore y hy hyY hthin epsilon
  have hcq : boundaryPoint (extendPoint q y)∈core d j := by
    simpa [boundaryPoint,extendPoint] using hcore
  have ha := hbound j (extendPoint q y) hy hcq hyY epsilon
  have hbnd := profile_density_bound d (extendPoint q y) epsilon
    (K*(y/(rootDistance d q)^2+y^(beta-1)/(rootDistance d q)^beta))
    (hprofile q y hy hthin)
  have hh := mul_le_mul_of_nonneg_left hbnd
    (show 0≤C^2*(amplitudeSize s)^2 by positivity)
  apply ha.trans
  convert hh using 1
  dsimp [extendPoint]
  ring

end KWTargetFermiThinSourceBound
