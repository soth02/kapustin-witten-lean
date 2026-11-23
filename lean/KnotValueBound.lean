import KnotValueBoundary
import KnotBarrierComparison

/-! Actual simple-knot scalar value bound on the entire positive hemisphere.
The scalar PDE, ordinary value estimate, bounded comparison and harmonic
puncture regularizer are all consumed by the finite-domain comparison. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotValueBound
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWKnotValue KWKnotValueGeometry KWKnotValueOrdinary
open KWKnotBarrierDomain KWKnotBarrierComparison KWKnotValueBoundary
open KWCoordinateLaplacian KWKnotEquation Set

theorem actual_reduced_knot_value (d : Data) (ha : 0 < d.a) (hs : ScalarData d) :
    ReducedKnotValueBound d := by
  obtain ⟨K,hK,hcoarse⟩ := reduced_coarse_bound d ha hs.2.2.1
  obtain ⟨B,hB,houter⟩ := outer_linear_bound d ha hs
  intro j
  let r : ℝ := d.a/8
  have hr : 0 < r := by dsimp [r]; positivity
  have hra : r < d.a/4 := by dsimp [r]; linarith
  let Ω := halfBall (center d j) r
  have hR (p : KWCoordinateLaplacian.Point) (hp : p ∈ Ω) :
      distance d j (spatialPoint p) < r := (radius_mem_iff (center d j) r p hr).mp hp |>.2
  have hregion (p : KWCoordinateLaplacian.Point) (hp : p ∈ Ω) : p ∈ region d j := by
    refine ⟨hp.1,?_⟩
    have ho := ha.trans_le (other_factor_lower d ha j (spatialPoint p) ((hR p hp).le.trans hra.le))
    exact Real.sqrt_pos.mp ho
  let c : KWCoordinateLaplacian.Point → ℝ := fun p =>
    (1/p.2.2^2-1/fullSquare (center d j) p)*KWScalarResponse.response (reducedSpatial d j p)
  have hcref (p : KWCoordinateLaplacian.Point) (hp : p ∈ Ω) :
      0 ≤ 1/p.2.2^2-1/fullSquare (center d j) p := by
    have hle : p.2.2^2 ≤ fullSquare (center d j) p := by
      dsimp [fullSquare]
      nlinarith [sq_nonneg (p.1-center d j),sq_nonneg p.2.1]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hp.1) hle)
  have hcompare := punctured_height_comparison (center d j) r B K hr hB
    (reducedSpatial d j) c
    (fun p hp => hcoarse j (spatialPoint p) hp.1 ((hR p hp).le.trans hra.le))
    (fun p hp => (reduced_smooth d j hs.1 p (hregion p hp)).continuousAt.continuousWithinAt)
    (fun p hp => (reduced_equation d j hs.1 hs.2.1 p hp.1 (hregion p hp).2).1)
    (fun p hp => mul_nonneg (hcref p hp) (KWScalarResponse.positive _).le)
    (by
      intro p hp
      rw [(reduced_equation d j hs.1 hs.2.1 p hp.1 (hregion p hp).2).2]
      dsimp [c]
      rw [mul_assoc,KWScalarResponse.response_mul]
      ring)
    (fun p hp hy hne => bottom_trace d ha hs j r hr hra.le p hp hy hne)
    (by
      intro p hp hy
      have hsq : square (center d j) p = r^2 := by
        rcases (frontier_facts (center d j) r p hp).2.2 with hh | hh
        · exact False.elim (hy.ne' hh)
        · exact hh
      have he : distance d j (spatialPoint p) = r := by
        change radius (center d j) p = r
        have hn : 0 ≤ radius (center d j) p := Real.sqrt_nonneg _
        have hs := radius_square (center d j) p
        nlinarith
      have hop := ha.trans_le (other_factor_lower d ha j (spatialPoint p) (he ▸ hra.le))
      refine ⟨(reduced_smooth d j hs.1 p ⟨hy,Real.sqrt_pos.mp hop⟩).continuousAt,?_⟩
      exact houter j r hr hra.le (spatialPoint p) hy he)
  refine ⟨r,hr,hra,B,hB,?_⟩
  intro p hy hpr
  have hp : (p 1,p 2,p 3) ∈ halfBall (center d j) r :=
    (radius_mem_iff (center d j) r _ hr).mpr ⟨hy,hpr⟩
  have hv := hcompare (p 1,p 2,p 3) hp
  rw [←reducedRemainder_spatial d j p] at hv
  exact hv

end KWKnotValueBound
