import KWBoundaryGauge

noncomputable section
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWKnotEquation
open KWStaticKWReconstruction KWStaticKWAlgebra KWScalarCoordinateBridge KWJointC2Reconstruction
open KWA3EuclideanCoordinates
open scoped ContDiff Topology

namespace KWBoundaryModel

private theorem gradient_sub (d : Data) (hs : ScalarSmooth d) (j : Fin 2) (p : Point)
    (hp : spatialPoint p ∈ region d j) (i : Fin 3) :
    gradient (U d) i p - gradient (liftSpatial (reference d j)) i p =
      gradient (KWKnotValue.reducedRemainder d j) i p := by
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  have hu := (hs.contDiffAt (ho.mem_nhds hp.1)).differentiableAt (by simp)
  have hm := (reference_smooth d j _ hp).differentiableAt (by simp)
  have du := hasCoordDeriv_of_differentiable d.scalar p i hu
  have dm := hasCoordDeriv_of_differentiable (reference d j) p i hm
  have h := (hasDerivAt_spatialLine p i (p i.succ)).continuousAt.tendsto
  rw [spatialLine_center] at h
  have eq : KWStaticKWDerivatives.slice (KWKnotValue.reducedRemainder d j) p i.succ =ᶠ[𝓝 (p i.succ)]
      KWStaticKWDerivatives.slice (fun q => U d q - liftSpatial (reference d j) q) p i.succ := by
    filter_upwards [h.eventually ((region_open d j).mem_nhds hp)] with t ht
    exact reduced_eq_model d j _ ht
  rw [show gradient (U d) i p = _ from du.deriv, show gradient (liftSpatial (reference d j)) i p = _ from dm.deriv]
  exact ((du.sub dm).congr_of_eventuallyEq eq).deriv.symm

private theorem transverse (y R m u X : ℝ) (hy : 0 < y) (hr : 0 < R)
    (hmodel : |Real.exp (-m)*X| ≤ 1/y) (he : 0 ≤ u-m) (hb : u-m ≤ y^2/R) :
    |Real.exp (-u)*X-Real.exp (-m)*X| ≤ y/R := by
  have hex : Real.exp (-(u-m)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdiff : |Real.exp (-(u-m))-1| ≤ u-m := by
    rw [abs_of_nonpos (sub_nonpos.mpr hex)]
    linarith [Real.add_one_le_exp (-(u-m))]
  have hre : Real.exp (-u)*X-Real.exp (-m)*X =
      (Real.exp (-m)*X)*(Real.exp (-(u-m))-1) := by
    rw [show -u = -m + -(u-m) by ring, Real.exp_add]
    ring
  rw [hre, abs_mul]
  calc
    _ ≤ (1/y)*(y^2/R) := mul_le_mul hmodel (hdiff.trans hb) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

private theorem component_norm {g f : Vec} {v w X Y T : ℝ} (ht : 0 ≤ T)
    (hg : ∀ i, |g i-f i| ≤ T) (hx : |v*X-w*X| ≤ T) (hy : |v*Y-w*Y| ≤ T) :
    ‖(staticA g-staticA f, staticPhi v X Y g-staticPhi w X Y f)‖ ≤ T := by
  rw [Prod.norm_def,max_le_iff]
  constructor <;> apply (pi_norm_le_iff_of_nonneg ht).mpr <;> intro i <;>
    apply (pi_norm_le_iff_of_nonneg ht).mpr <;> intro k <;>
    fin_cases i <;> fin_cases k <;> simp [staticA,staticPhi,Real.norm_eq_abs] <;>
    first | assumption | exact hg _ | simpa only [neg_add_eq_sub,abs_sub_comm] using hg 0 |
      simpa only [neg_add_eq_sub,abs_sub_comm] using hy

/-- The physical straight solution differs from the exact local model by O(y/R)
in the Euclidean norm of all 24 coefficients, including grazing directions. -/
theorem static_field (b : Fin 2 → ℝ → ℝ) :
    let d := KWFixedProfiles.datum b
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (p : Point), 0 < p 3 →
      distance d j p < 1/4 →
      ‖euclideanState (correctionValue (subtractCorrection (staticBackground d) (model d j)) p)‖
        ≤ C*(p 3/distance d j p) := by
  let d := KWFixedProfiles.datum b
  obtain ⟨B,hB,grad⟩ := scalar_gradient b
  refine ⟨Real.sqrt 24 * max B 1, by positivity, ?_⟩
  intro j p hy hr
  let z := spatialPoint p
  let y := p 3
  let R := distance d j p
  let m := reference d j z
  have hr0 : 0 < R := hy.trans_le (KWKnotJetGeometry.height_le_distance d j p hy)
  have hd : d.a = 4 := rfl
  have hp : z ∈ region d j := KWKnotJetGeometry.small_radius_region d (by rw [hd]; norm_num) j p hy
    (by rw [hd]; linarith)
  have e := scalar_barrier b j p hy (by linarith)
  change 0 ≤ KWKnotValue.reducedRemainder d j p ∧ KWKnotValue.reducedRemainder d j p ≤ y^2/R at e
  have he : KWKnotValue.reducedRemainder d j p = U d p-m := reduced_eq_model d j z hp
  rw [he] at e
  have hx := reference_exp d j z hp
  have hpot : Pr d p^2 + KWTargetApproximation.Pi d p^2 =
      KWPolynomialKWReconstruction.potential (roots d) z := polynomial_potential _ _
  have he2 : Real.exp (-2*m) = (Real.exp (-m))^2 := by rw [← Real.exp_nat_mul]; congr 1; ring
  change KWPolynomialKWReconstruction.potential (roots d) z * Real.exp (-2*m) = 1/y^2 - _ at hx
  rw [← hpot,he2] at hx
  have hn : 0 ≤ 1/fullSquare (center d j) z := one_div_nonneg.mpr (full_square_positive _ _ hp.1).le
  have hsum : (Real.exp (-m)*Pr d p)^2 + (Real.exp (-m)*KWTargetApproximation.Pi d p)^2 ≤ (1/y)^2 := by
    rw [div_pow,one_pow]
    nlinarith only [hx,hn]
  have coef {X W : ℝ} (h : X^2+W^2 ≤ (1/y)^2) : |X| ≤ 1/y := by
    have hpos : 0 < 1/y := one_div_pos.mpr hy
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg W], by nlinarith [sq_nonneg W]⟩
  have hx' := transverse y R m (U d p) (Pr d p) hy hr0 (coef hsum) e.1 e.2
  have hy' := transverse y R m (U d p) (KWTargetApproximation.Pi d p) hy hr0
    (coef (W := Real.exp (-m)*Pr d p) (by linarith only [hsum])) e.1 e.2
  have ratio : 0 ≤ y/R := div_nonneg hy.le hr0.le
  have hm : y/R ≤ max B 1 * (y/R) := le_mul_of_one_le_left ratio (le_max_right _ _)
  have hg (i : Fin 3) : |gradient (U d) i p - gradient (liftSpatial (reference d j)) i p| ≤ max B 1*(y/R) := by
    rw [gradient_sub d KWReferenceCurvature.scalar_data.1 j p hp i]
    exact (grad j p hy hr i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ratio)
  have hnrm := component_norm (hm.trans' ratio) hg (hx'.trans hm) (hy'.trans hm)
  apply (euclideanState_norm_bound _).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hnrm (Real.sqrt_nonneg 24)

end KWBoundaryModel
