import KWFixedProfiles

noncomputable section
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetBoundary
open KWKnotValue KWKnotValueGeometry KWKnotEquation
open scoped ContDiff

namespace KWBoundaryModel

/-- The local model keeps the actual polynomial and its nonvanishing second factor. -/
def model (d : Data) (j : Fin 2) : Correction :=
  staticBackground {d with scalar := reference d j}

theorem model_equations (d : Data) (j : Fin 2) (p : Point)
    (hp : KWScalarCoordinateBridge.spatialPoint p ∈ region d j) :
    KWStaticKWReconstruction.FullKW (model d j).1 (model d j).2 p := by
  let z := KWScalarCoordinateBridge.spatialPoint p
  have hc : ContDiffAt ℝ 2 (reference d j) z :=
    (reference_smooth d j z hp).of_le (WithTop.coe_le_coe.mpr le_top)
  have hh := KWJointC2Reconstruction.hessian_symmetric (reference d j) p hc
  apply (KWSpatialReconstructionJets.spatial_finite_root_reconstruction_iff
    (roots d) (reference d j) p _ (KWJointC2Reconstruction.scalar_spatial_jets _ _ hc)
    (KWJointC2Reconstruction.gradient_spatial_jets _ _ hc) (hh 0 2) (hh 1 2)).mpr
  change KWCoordinateLaplacian.laplacian (reference d j) z +
    KWPolynomialKWReconstruction.potential (roots d) z * Real.exp (-2 * reference d j z) = 0
  rw [(reference_regular_laplacian d j z hp.1 hp.2).2, reference_exp d j z hp]
  ring

private theorem log_barrier {u y R H V : ℝ} (hy : 0 < y) (hr : 0 < R) (hsmall : R ≤ 1)
    (hh : 4 ≤ H) (hv : H ≤ V) (hsq : V^2 = H^2 + y^2)
    (lo : Real.log (y*(R*V)) ≤ u) (hi : u ≤ Real.log (y*(R*V+y^2/3))) :
    0 ≤ u - (Real.log H + Real.log (y*R)) ∧
    u - (Real.log H + Real.log (y*R)) ≤ y^2/R := by
  have hH : 0 < H := by linarith
  have hden := mul_pos (mul_pos hy hr) hH
  rw [← Real.log_mul hH.ne' (mul_pos hy hr).ne', mul_comm H]
  constructor
  · apply sub_nonneg.mpr
    exact (Real.log_le_log hden (by nlinarith [mul_le_mul_of_nonneg_left hv (mul_pos hy hr).le])).trans lo
  · have hnum : 0 < y*(R*V+y^2/3) := by have := hH.trans_le hv; positivity
    have hfactor : 0 ≤ V+H-1 := by linarith
    have hdiff : V-H ≤ y^2 := by nlinarith only [hsq, mul_nonneg (sub_nonneg.mpr hv) hfactor]
    calc
      _ ≤ Real.log (y*(R*V+y^2/3)) - Real.log (y*R*H) := sub_le_sub_right hi _
      _ = Real.log ((y*(R*V+y^2/3))/(y*R*H)) := (Real.log_div hnum.ne' hden.ne').symm
      _ ≤ _ := Real.log_le_sub_one_of_pos (div_pos hnum hden)
      _ ≤ y^2/R := by
        rw [sub_le_iff_le_add, div_le_iff₀ hden]
        have he : (y^2/R+1)*(y*R*H) = y*(y^2*H+R*H) := by field_simp; ring
        rw [he]
        apply mul_le_mul_of_nonneg_left _ hy.le
        nlinarith only [mul_le_mul_of_nonneg_left hdiff hr.le,
          mul_le_mul_of_nonneg_right hsmall (sq_nonneg y),
          mul_le_mul_of_nonneg_left hh (sq_nonneg y)]

/-- Sharp barrier for the scalar actually chosen in the release on the full half-ball. -/
theorem scalar_barrier (b : Fin 2 → ℝ → ℝ) (j : Fin 2) (p : Point)
    (hy : 0 < p 3) (hr : distance (KWFixedProfiles.datum b) j p < 1) :
    let d := KWFixedProfiles.datum b
    0 ≤ reducedRemainder d j p ∧
      reducedRemainder d j p ≤ (p 3)^2 / distance d j p := by
  let d := KWFixedProfiles.datum b
  let z := KWScalarCoordinateBridge.spatialPoint p
  have hd : d.a = 4 := rfl
  have hh := other_factor_lower d (by rw [hd]; norm_num) j p (by rw [hd]; linarith)
  rw [hd] at hh
  have bounds := (Classical.choose_spec KWExistentialSource.reference).2 z hy
  change Real.log (p 3 * distanceProduct d p) ≤ U d p ∧
    U d p ≤ Real.log (p 3 * (distanceProduct d p + (p 3)^2/3)) at bounds
  rw [root_distance_product d j p] at bounds
  exact log_barrier hy (hy.trans_le (KWKnotJetGeometry.height_le_distance d j p hy)) hr.le hh
    (own_factor_le_radius d (Fin.rev j) p) (distance_decomposition d (Fin.rev j) p) bounds.1 bounds.2

open KWKnotNormalization KWKnotJetGeometry KWA3ScalarRescaleDefs
open KWA3ScalarForcingHolder (scalarBall coefficient)
open KWStaticKWReconstruction (gradient)
open KWScalarSchauderGradient KWSmallValueGradient

/-- Unscaled spatial derivatives of the model-subtracted scalar are O(y/R),
uniformly up to the equator. -/
theorem scalar_gradient (b : Fin 2 → ℝ → ℝ) :
    let d := KWFixedProfiles.datum b
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (p : Point), 0 < p 3 →
      distance d j p < 1/4 → ∀ i : Fin 3,
        |gradient (reducedRemainder d j) i p| ≤ C * (p 3 / distance d j p) := by
  let d := KWFixedProfiles.datum b
  have hs : ScalarData d := KWReferenceCurvature.scalar_data
  have ha : d.a = 4 := rfl
  obtain ⟨Q,hQ,hcoef⟩ := normalized_coefficient_uniform
  obtain ⟨C,hC,est⟩ := small_value_gradient_bound KWActualScalarSchauder.actual_classical_scalar_schauder
    8 8 Q (by norm_num) (by norm_num) hQ
  refine ⟨C,hC,?_⟩
  intro j p hy hp i
  let R := distance d j p
  let y := p 3
  have hyr : y ≤ R := height_le_distance d j p hy
  have hr : 0 < R := hy.trans_le hyr
  have hrsmall : R < 1/4 := hp
  have hS : 0 ≤ y^2/R := div_nonneg (sq_nonneg _) hr.le
  have hy1 : y ≤ 1 := by linarith
  have hS1 : y^2/R ≤ 1 := (div_le_one hr).mpr (by nlinarith [mul_le_mul_of_nonneg_left hy1 (show 0 ≤ y from hy.le)])
  have cube := normalized_cube_region d (by rw [ha]; norm_num) j (1/2) (by norm_num)
    (by rw [ha]; norm_num) p hy (by change R < _; linarith)
  have value : ∀z ∈ scalarBall, |normalized d j p z| ≤ 8*(y^2/R) := by
    intro z hz
    let q := transversePoint p (p 3) z
    have hh := cube z hz
    have hrq : R/2 ≤ distance d j q := (KWScalarNormalizedGeometry.distance_comparison d p z hz j).1
    have hyq : q 3 ≤ 2*y := hh.2.2.2
    have hqsmall : distance d j q < 1/2 := hh.2.1
    have h := scalar_barrier b j q hh.2.2.1 (by linarith : distance d j q < 1)
    rw [normalized_literal,abs_of_nonneg h.1]
    apply h.2.trans
    have hRq : 0 < distance d j q := (half_pos hr).trans_le hrq
    calc
      _ ≤ (2*y)^2/(R/2) := div_le_div₀ (by positivity)
        (by nlinarith [sq_le_sq' (show -(2*y) ≤ q 3 by linarith [hh.2.2.1]) hyq])
        (half_pos hr) hrq
      _ = _ := by ring
  have cf := hcoef d j p hy
  have hg := est (y^2/R) hS (normalized d j p)
    (fun z => coefficient z-radialCoefficient (knotParameter d j p,z))
    (normalized_smooth d j hs.1 p scalarBall (fun z hz => (cube z hz).1))
    (fun z hz => (value z hz).trans (mul_le_of_le_one_right (by norm_num) hS1)) value cf.1 cf.2 (by
      intro z hz
      dsimp only
      rw [normalized_equation d j hs.1 hs.2.1 p z (cube z hz).1 hy.ne',
        radial_coefficient_actual d j p hy z]
      rfl)
  have hi := (norm_le_pi_norm (canonicalGradient (normalized d j p) 0) i).trans hg
  change |spatialDeriv (normalized d j p) 0 i| ≤ _ at hi
  rw [normalized_gradient_center d j hs.1 p
    (small_radius_region d (by rw [ha]; norm_num) j p hy (by rw [ha]; change R < _; linarith)) i,
    abs_mul,abs_of_pos hy] at hi
  apply (mul_le_mul_left hy).mp
  calc
    _ ≤ C*(y^2/R) := hi
    _ = _ := by change C*(y^2/R) = y*(C*(y/R)); ring

end KWBoundaryModel
