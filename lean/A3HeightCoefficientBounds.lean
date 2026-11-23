import A1BackgroundGlobal
import A3ConstantPrincipalRows
import A3WeakCoordinateMeasure

noncomputable section
namespace KWA3HeightCoefficientBounds
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetBoundary
open KWTargetScalarImport KWTargetBentSupport KWStaticKWAlgebra
open KWA1BackgroundInteraction KWA3ConstantPrincipalRows Set

/-- Inverse alignment enlarges a physical boundary window only by the fixed
deformation support. This is an exact support statement, not a properness bound. -/
theorem inverse_boundary_window (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (p : Point)
    (hp : boundaryPoint p ∈ K) :
    boundaryPoint (Function.invFun (alignment d s) p) ∈ K ∪ window d := by
  by_cases hw : boundaryPoint (Function.invFun (alignment d s) p) ∈ window d
  · exact Or.inr hw
  · have he := KWA1BackgroundTransport.alignment_outside d hd s
      (Function.invFun (alignment d s) p) (Or.inl hw)
    rw [Function.rightInverse_invFun hg.2.1.surjective p] at he
    exact Or.inl (he ▸ hp)

/-- Actual physical approximation, with one constant and bend radius before
all amplitudes and points. Both root collars are included by the static import. -/
theorem compact_physical_background (d : Data) (hd : ValidData d) (hI : I0 d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ p : Point, p ∈ halfSpace →
      boundaryPoint p ∈ K → p 3 ≤ H →
      ‖p 3 • correctionValue (approximation d s) p‖ ≤ C := by
  obtain ⟨C0,hC0,h0⟩ := KWA1StaticBounds.compact_static_bound d hd hI
    (K ∪ window d) (hK.union (window_compact d hd)) H
  obtain ⟨C1,hC1,r1,hr1,h1⟩ := KWA1BackgroundGlobal.global_background_difference d hd hI
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨C1+C0,add_nonneg hC1 hC0,min 1 (min r1 rg),
    lt_min zero_lt_one (lt_min hr1 hrg),?_⟩
  intro s hs p hp hKp hH
  have hs1 : amplitudeSize s < r1 := lt_of_lt_of_le hs
    ((min_le_right _ _).trans (min_le_left _ _))
  have hsg : amplitudeSize s < rg := lt_of_lt_of_le hs
    ((min_le_right _ _).trans (min_le_right _ _))
  have hsunit : amplitudeSize s ≤ 1 := (lt_of_lt_of_le hs (min_le_left _ _)).le
  have hgeom := (hg s hsg).1
  let q := Function.invFun (alignment d s) p
  have hq : q ∈ halfSpace := KWA3WeakCoordinateMeasure.inverse_maps_halfSpace d s hgeom hp
  have hqy : q 3 = p 3 := inverse_alignment_height d s hgeom.2.1.surjective p
  have hF : alignment d s q = p := Function.rightInverse_invFun hgeom.2.1.surjective p
  have hqK : boundaryPoint q ∈ K ∪ window d := inverse_boundary_window d hd s hgeom K p hKp
  have hext : extendPoint (boundaryPoint q) (q 3) = q := by
    ext i; fin_cases i <;> rfl
  have hstatic := h0 (boundaryPoint q) hqK (q 3) hq (hqy ▸ hH)
  rw [hext,hqy] at hstatic
  have hdiff := h1 s hs1 q hq
  rw [hF,hqy] at hdiff
  calc
    _ = ‖p 3 • (correctionValue (approximation d s) p -
        correctionValue (staticBackground d) q) +
        p 3 • correctionValue (staticBackground d) q‖ := by rw [← smul_add]; simp
    _ ≤ ‖p 3 • (correctionValue (approximation d s) p -
        correctionValue (staticBackground d) q)‖ +
        ‖p 3 • correctionValue (staticBackground d) q‖ := norm_add_le _ _
    _ ≤ C1 * amplitudeSize s + C0 := add_le_add hdiff hstatic
    _ ≤ C1+C0 := by nlinarith

/-- The actual all-eight-row zeroth-order operator, uniformly controlled in
the physical coordinates. Its operator norm is inherited from the certified
finite bilinear interaction, not supplied as an analytic premise. -/
theorem compact_physical_coefficient (d : Data) (hd : ValidData d) (hI : I0 d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ p : Point, p ∈ halfSpace →
      boundaryPoint p ∈ K → p 3 ≤ H →
      ‖p 3 • physicalCoefficient (approximation d s) p‖ ≤ C := by
  obtain ⟨C,hC,r,hr,h⟩ := compact_physical_background d hd hI K hK H
  refine ⟨‖boundedInteraction‖*C,mul_nonneg (norm_nonneg boundedInteraction) hC,r,hr,?_⟩
  intro s hs p hp hKp hH
  change ‖p 3 • boundedInteraction (correctionValue (approximation d s) p)‖ ≤ _
  rw [← map_smul]
  exact (boundedInteraction.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h s hs p hp hKp hH) (norm_nonneg boundedInteraction))

/-- On a height-comparable patch, rescaling by the center height preserves
the uniform C0 coefficient bound. The boundary window and height cap refer to
the actual physical evaluation point. -/
theorem compact_rescaled_coefficient (d : Data) (hd : ValidData d) (hI : I0 d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ p : Point, p ∈ halfSpace →
      boundaryPoint p ∈ K → p 3 ≤ H → ∀ h : ℝ, 0 ≤ h → h ≤ 2 * p 3 →
      ‖h • physicalCoefficient (approximation d s) p‖ ≤ C := by
  obtain ⟨C,hC,r,hr,hb⟩ := compact_physical_coefficient d hd hI K hK H
  refine ⟨2*C,by positivity,r,hr,?_⟩
  intro s hs p hp hKp hH h hh hhy
  have he := hb s hs p hp hKp hH
  have hy : 0 < p 3 := hp
  rw [norm_smul (p 3) (physicalCoefficient (approximation d s) p),Real.norm_eq_abs,abs_of_pos hy] at he
  rw [norm_smul h (physicalCoefficient (approximation d s) p),Real.norm_eq_abs,abs_of_nonneg hh]
  nlinarith [norm_nonneg (physicalCoefficient (approximation d s) p)]

/-- An actual coordinate ball of radius half the center height satisfies the
height comparability used above. This ball uses the fixed coordinate norm;
physical Euclidean balls are contained in it. -/
theorem compact_height_ball_coefficient (d : Data) (hd : ValidData d) (hI : I0 d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ p : Point, p ∈ halfSpace → ∀ q : Point,
      q ∈ Metric.ball p (p 3 / 2) → boundaryPoint q ∈ K → q 3 ≤ H →
      ‖p 3 • physicalCoefficient (approximation d s) q‖ ≤ C := by
  obtain ⟨C,hC,r,hr,hb⟩ := compact_rescaled_coefficient d hd hI K hK H
  refine ⟨C,hC,r,hr,?_⟩
  intro s hs p hp q hq hKq hH
  have hn : ‖q-p‖ < p 3/2 := by simpa only [Metric.mem_ball,dist_eq_norm] using hq
  have hdif : |q 3-p 3| ≤ ‖q-p‖ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (q-p) (3 : Fin 4)
  have hlo := (abs_le.mp hdif).1
  have hp0 : 0 < p 3 := hp
  have hq0 : q ∈ halfSpace := by change 0 < q 3; linarith
  exact hb s hs q hq0 hKq hH (p 3) hp0.le (by linarith)

end KWA3HeightCoefficientBounds
