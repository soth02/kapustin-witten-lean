import KnotJetGeometry
import SmallValueGradient

/-! Actual canonical knot gradients from a raw value bound and the retained
scalar Schauder estimate. All heights are positive; no angle is excluded. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotJetEstimate
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWKnotValue
open KWKnotNormalization KWKnotJetGeometry KWA3ScalarRescaleDefs
open KWA3ScalarForcingHolder (scalarBall coefficient)
open KWA3ScalarSchauder KWSmallValueGradient KWScalarSchauderGradient
open KWStaticKWReconstruction (gradient)

theorem reduced_value_gradient (d : Data) (ha : 0<d.a) (hs : ScalarSmooth d)
    (hS1 : S1 d) (hSch : ClassicalScalarSchauder) (hvalue : ReducedKnotValueBound d) :
    ∀j : Fin 2, ∃C : ℝ, 0≤C ∧ ∃rho : ℝ, 0<rho ∧ rho<d.a/4 ∧
      ∀p : Point,0<p 3 →distance d j p<rho →
        |reducedRemainder d j p|≤C*distance d j p ∧
        ∀i : Fin 3, |p 3*gradient (reducedRemainder d j) i p|≤C*distance d j p := by
  obtain ⟨Q,hQ,hcoef⟩ := normalized_coefficient_uniform
  intro j
  obtain ⟨r0,hr0,hra,A,hA,hval⟩ := hvalue j
  obtain ⟨D,hD,hgrad⟩ := small_value_gradient_bound hSch (2*A) (2*A) Q
    (by positivity) (by positivity) hQ
  refine ⟨(A+D)/r0,div_nonneg (add_nonneg hA hD) hr0.le,r0/2,
    half_pos hr0,(by linarith),?_⟩
  intro p hy hp
  have hyr := height_le_distance d j p hy
  have hS : 0≤p 3/r0 := (div_pos hy hr0).le
  have hSsmall : p 3/r0≤1 := (div_le_one hr0).mpr (by linarith)
  have hcube := normalized_cube_region d ha j r0 hr0 hra p hy hp
  have hnormVal : ∀z∈scalarBall, |normalized d j p z|≤(2*A)*(p 3/r0) := by
    intro z hz
    rw [normalized_literal]
    have hh := hcube z hz
    have hb := hval _ hh.2.2.1 hh.2.1
    calc
      _ ≤ A*((transversePoint p (p 3) z) 3)/r0 := hb
      _ ≤ A*(2*p 3)/r0 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh.2.2.2 hA) hr0.le
      _ = _ := by ring
  have hnormM : ∀z∈scalarBall, |normalized d j p z|≤2*A := by
    intro z hz
    exact (hnormVal z hz).trans (mul_le_of_le_one_right (by positivity) hSsmall)
  have hnsm := normalized_smooth d j hs p scalarBall (fun z hz=>(hcube z hz).1)
  have hcf := hcoef d j p hy
  have hgp := hgrad (p 3/r0) hS (normalized d j p)
    (fun z=>coefficient z-radialCoefficient (knotParameter d j p,z))
    hnsm hnormM hnormVal hcf.1 hcf.2 (by
      intro z hz
      dsimp only
      rw [normalized_equation d j hs hS1 p z (hcube z hz).1 hy.ne',
        radial_coefficient_actual d j p hy z]
      rfl)
  constructor
  · have hv := hval p hy (by linarith)
    calc
      _ ≤ A*p 3/r0 := hv
      _ ≤ A*distance d j p/r0 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hyr hA) hr0.le
      _ ≤ (A+D)/r0*distance d j p := by
        have hr : 0≤distance d j p := Real.sqrt_nonneg _
        calc
          _ = (A/r0)*distance d j p := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) hr0.le) hr
  · intro i
    have hg := (norm_le_pi_norm (canonicalGradient (normalized d j p) 0) i).trans hgp
    change |spatialDeriv (normalized d j p) 0 i|≤_ at hg
    rw [normalized_gradient_center d j hs p
      (small_radius_region d ha j p hy (hp.trans (by linarith))) i] at hg
    calc
      _ ≤ D*(p 3/r0) := hg
      _ ≤ D*(distance d j p/r0) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hyr hr0.le) hD
      _ ≤ (A+D)/r0*distance d j p := by
        have hr : 0≤distance d j p := Real.sqrt_nonneg _
        calc
          _ = (D/r0)*distance d j p := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA) hr0.le) hr

end KWKnotJetEstimate
