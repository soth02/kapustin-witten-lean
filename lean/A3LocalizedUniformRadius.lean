import A3LocalizedCoefficient

noncomputable section
namespace KWA3LocalizedUniformRadius
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetBoundary
open KWTargetScalarImport KWTargetBentSupport KWStaticKWAlgebra
open KWA1BackgroundInteraction KWA3ConstantPrincipalRows KWA3HeightCoefficientBounds
open KWA3LocalizedCoefficient KWA3HeightForcingLp Set

/-- The global background-difference and geometry radii are chosen BEFORE
every compact boundary window and finite height cap. Only the bound constant
depends on the window and cap. This is proved from the actual data estimates,
not obtained by exchanging existential quantifiers in a compact estimate. -/
theorem uniform_background_radius (d : Data) (hd : ValidData d) (hI : I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ K : Set BoundaryPoint, IsCompact K → ∀ H : ℝ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Amplitude, amplitudeSize s < rho →
        ∀ p ∈ halfSpace, boundaryPoint p ∈ K → p 3 ≤ H →
          ‖p 3 • correctionValue (approximation d s) p‖ ≤ C := by
  obtain ⟨C1,hC1,r1,hr1,h1⟩ := KWA1BackgroundGlobal.global_background_difference d hd hI
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min 1 (min r1 rg),lt_min zero_lt_one (lt_min hr1 hrg),?_⟩
  intro K hK H
  obtain ⟨C0,hC0,h0⟩ := KWA1StaticBounds.compact_static_bound d hd hI
    (K ∪ window d) (hK.union (window_compact d hd)) H
  refine ⟨C1+C0,add_nonneg hC1 hC0,?_⟩
  intro s hs p hp hKp hH
  have hs1 : amplitudeSize s < r1 := hs.trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hsg : amplitudeSize s < rg := hs.trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hsunit : amplitudeSize s ≤ 1 := (hs.trans_le (min_le_left _ _)).le
  have hgeom := (hg s hsg).1
  let q := Function.invFun (alignment d s) p
  have hq : q ∈ halfSpace := KWA3WeakCoordinateMeasure.inverse_maps_halfSpace d s hgeom hp
  have hqy : q 3 = p 3 := inverse_alignment_height d s hgeom.2.1.surjective p
  have hF : alignment d s q = p := Function.rightInverse_invFun hgeom.2.1.surjective p
  have hqK : boundaryPoint q ∈ K ∪ window d := inverse_boundary_window d hd s hgeom K p hKp
  have hext : extendPoint (boundaryPoint q) (q 3) = q := by ext i; fin_cases i <;> rfl
  have hstatic := h0 (boundaryPoint q) hqK (q 3) hq (hqy ▸ hH)
  rw [hext,hqy] at hstatic
  have hdiff := h1 s hs1 q hq
  rw [hF,hqy] at hdiff
  calc
    _ = ‖p 3 • (correctionValue (approximation d s) p -
        correctionValue (staticBackground d) q) + p 3 • correctionValue (staticBackground d) q‖ := by
      rw [←smul_add]; simp
    _ ≤ ‖p 3 • (correctionValue (approximation d s) p - correctionValue (staticBackground d) q)‖ +
        ‖p 3 • correctionValue (staticBackground d) q‖ := norm_add_le _ _
    _ ≤ C1*amplitudeSize s+C0 := add_le_add hdiff hstatic
    _ ≤ C1+C0 := by nlinarith

theorem uniform_coefficient_radius (d : Data) (hd : ValidData d) (hI : I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ K : Set BoundaryPoint, IsCompact K → ∀ H : ℝ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Amplitude, amplitudeSize s < rho →
        ∀ p ∈ halfSpace, boundaryPoint p ∈ K → p 3 ≤ H →
          ‖p 3 • physicalCoefficient (approximation d s) p‖ ≤ C := by
  obtain ⟨rho,hrho,h⟩ := uniform_background_radius d hd hI
  refine ⟨rho,hrho,?_⟩
  intro K hK H
  obtain ⟨C,hC,hb⟩ := h K hK H
  refine ⟨‖boundedInteraction‖*C,mul_nonneg (norm_nonneg boundedInteraction) hC,?_⟩
  intro s hs p hp hpK hpH
  change ‖p 3 • boundedInteraction (correctionValue (approximation d s) p)‖ ≤ _
  rw [←map_smul]
  exact (boundedInteraction.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hb s hs p hp hpK hpH) (norm_nonneg boundedInteraction))

/-- One amplitude radius serves all compact CENTER windows, height caps,
and normalized balls. The constant is allowed to depend on the window/cap,
but no evaluation-window hypothesis or local amplitude threshold is present. -/
theorem uniform_localized_coefficient_radius (d : Data) (hd : ValidData d) (hI : I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ K : Set BoundaryPoint, IsCompact K → ∀ H : ℝ, 0 ≤ H →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Amplitude, amplitudeSize s < rho →
        ∀ p ∈ halfSpace, boundaryPoint p ∈ K → p 3 ≤ H → ∀ z ∈ normalizedBall,
          ‖p 3 • physicalCoefficient (approximation d s) (p+(p 3) • z)‖ ≤ C := by
  obtain ⟨rho,hrho,hcoef⟩ := uniform_coefficient_radius d hd hI
  refine ⟨rho,hrho,?_⟩
  intro K hK H hH
  obtain ⟨R,hR,hKR,hpoints⟩ := compact_window_localization K hK H hH
  obtain ⟨C,hC,hb⟩ := hcoef (enlargedBoundaryWindow R H)
    (enlargedBoundaryWindow_compact R H) ((5/4 : ℝ)*H)
  refine ⟨2*C,by positivity,?_⟩
  intro s hs p hp hpK hpH z hz
  obtain ⟨hwindow,hcap,hq,hscale⟩ := hpoints p hp hpK hpH z hz
  have hh : 0 < p 3 := hp
  have he := hb s hs _ hq hwindow hcap
  rw [norm_smul ((p+(p 3) • z) 3) (physicalCoefficient (approximation d s) (p+(p 3) • z)),
    Real.norm_eq_abs,abs_of_pos hq] at he
  rw [norm_smul (p 3) (physicalCoefficient (approximation d s) (p+(p 3) • z)),
    Real.norm_eq_abs,abs_of_pos hh]
  nlinarith [norm_nonneg (physicalCoefficient (approximation d s) (p+(p 3) • z))]

end KWA3LocalizedUniformRadius
