import A1GeometryInverse
import A1BackgroundGlobal
import A3WeakCoordinateMeasure

noncomputable section
namespace KWA3UniformGeometryMeasure
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWAlignedAugmentedSource KWA1GeometryInverse KWA3WeakCoordinateMeasure
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Topology
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

/-- Conversion from the actual coordinate matrix to its operator norm in the
fixed four-dimensional coordinate norm. No differentiability premise needed. -/
theorem fderiv_norm_le_four_jacobian (F : Point → Point) (p : Point) :
    ‖fderiv ℝ F p‖ ≤ 4 * ‖jacobian F p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have hu : u = ∑ i : Fin 4, u i • coordinateVector i := by
    ext j
    simp [coordinateVector,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,eq_comm]
  have hcol (i : Fin 4) : ‖fderiv ℝ F p (coordinateVector i)‖ ≤ ‖jacobian F p‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    exact (norm_le_pi_norm (jacobian F p j) i).trans (norm_le_pi_norm (jacobian F p) j)
  calc
    ‖fderiv ℝ F p u‖ = ‖∑ i : Fin 4, u i • fderiv ℝ F p (coordinateVector i)‖ := by
      conv_lhs => rw [hu]
      simp only [map_sum,map_smul]
    _ ≤ ∑ i : Fin 4, ‖u i • fderiv ℝ F p (coordinateVector i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖u‖ * ‖jacobian F p‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm u i) (hcol i) (norm_nonneg _) (norm_nonneg _)
    _ = (4 * ‖jacobian F p‖) * ‖u‖ := by simp; ring

theorem matrix_norm_le_two (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : ‖M-1‖ ≤ 1) :
    ‖M‖ ≤ 2 := by
  calc
    ‖M‖ = ‖(M-1)+1‖ := by congr 1; abel
    _ ≤ ‖M-1‖+‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ := norm_add_le _ _
    _ ≤ 2 := by
      have hOne : ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ = 1 := by simp
      rw [hOne]
      linarith

/-- A fixed operator-norm ball gives a single determinant constant. Its
compact set lives in finite-dimensional linear-map space, not physical space. -/
theorem determinant_bound_on_operator_ball :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ A : Point →L[ℝ] Point, ‖A‖ ≤ 8 → |A.det| ≤ D := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Point →L[ℝ] Point) 8).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro A hA
  have hm : A ∈ closedBall (0 : Point →L[ℝ] Point) 8 := by simpa only [mem_closedBall,dist_zero_right] using hA
  exact (show |A.det| ≤ C from hC A hm).trans (le_max_left _ _)

/-- The radius and determinant constant are fixed before every amplitude and
point. All bounds follow from ValidData and the actual geometry theorems. -/
theorem uniform_geometry_measure (d : Data) (hd : ValidData d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ValidGeometry d s ∧ ∀ p ∈ halfSpace,
        ‖jacobian (alignment d s) p‖ ≤ 2 ∧
        ‖jacobian (Function.invFun (alignment d s)) (alignment d s p)‖ ≤ 2 ∧
        |(fderiv ℝ (alignment d s) p).det| ≤ D := by
  obtain ⟨C,hC,r,hr,hb⟩ := uniform_matrix_bounds d hd
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨D,hD,hdet⟩ := determinant_bound_on_operator_ball
  refine ⟨D,hD,min r (min rg (1/(C+1))),lt_min hr (lt_min hrg (by positivity)),?_⟩
  intro s hs
  have hsr := hs.trans_le (min_le_left _ _)
  have hrest := hs.trans_le (min_le_right _ _)
  have hsg := hrest.trans_le (min_le_left _ _)
  have hsmall := hrest.trans_le (min_le_right _ _)
  have ha : 0 ≤ amplitudeSize s := by unfold amplitudeSize; positivity
  have hCa : C*amplitudeSize s ≤ 1 := by
    have hm := (lt_div_iff₀ (by linarith : 0 < C+1)).mp hsmall
    nlinarith
  refine ⟨(hg s hsg).1,?_⟩
  intro p hp
  obtain ⟨hJ,hK,_⟩ := hb s hsr p hp
  have hj := matrix_norm_le_two _ (hJ.trans hCa)
  have hk := matrix_norm_le_two _ (hK.trans hCa)
  refine ⟨hj,hk,hdet _ ?_⟩
  exact (fderiv_norm_le_four_jacobian _ _).trans (by nlinarith)

/-- The aligned estimate also holds at every physical point, by the actual
inverse map and preservation of the open half-space. -/
theorem inverse_jacobian_norm_of_aligned_bound (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s)
    (hK : ∀ q ∈ halfSpace,
      ‖jacobian (Function.invFun (alignment d s)) (alignment d s q)‖ ≤ 2)
    (p : Point) (hp : p ∈ halfSpace) :
    ‖jacobian (Function.invFun (alignment d s)) p‖ ≤ 2 := by
  have h := hK (Function.invFun (alignment d s) p) (inverse_maps_halfSpace d s hg hp)
  simpa only [Function.rightInverse_invFun hg.2.1.surjective p] using h

/-- The forward and inverse actual derivative operators have one uniform
bound in the physical coordinate norm. -/
theorem derivative_operator_bounds (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (hJ : ∀ q ∈ halfSpace, ‖jacobian (alignment d s) q‖ ≤ 2)
    (hK : ∀ q ∈ halfSpace,
      ‖jacobian (Function.invFun (alignment d s)) (alignment d s q)‖ ≤ 2)
    (p : Point) (hp : p ∈ halfSpace) :
    ‖fderiv ℝ (alignment d s) p‖ ≤ 8 ∧
      ‖fderiv ℝ (Function.invFun (alignment d s)) p‖ ≤ 8 := by
  have hf := (fderiv_norm_le_four_jacobian (alignment d s) p)
  have hb := hJ p hp
  have hi := (fderiv_norm_le_four_jacobian (Function.invFun (alignment d s)) p)
  have hk := inverse_jacobian_norm_of_aligned_bound d s hg hK p hp
  constructor <;> nlinarith

/-- Uniform whole-half-space inverse-coordinate density bound. The arbitrary
nonnegative integrand is transported by the actual alignment and its Jacobian. -/
theorem inverse_integral_bound (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (D : ℝ) (hD : ∀ q ∈ halfSpace, |(fderiv ℝ (alignment d s) q).det| ≤ D)
    (g : Point → ℝ≥0∞) :
    (∫⁻ p, g (Function.invFun (alignment d s) p) ∂halfSpaceMeasure) ≤
      ENNReal.ofReal D * ∫⁻ q, g q ∂halfSpaceMeasure := by
  rw [diffeomorphism_integral (Function.invFun (alignment d s)) (alignment d s)
    hg.2.2.2.2.1 (Function.rightInverse_invFun hg.2.1.surjective)
    (Function.leftInverse_invFun hg.2.1.injective) (inverse_maps_halfSpace d s hg)
    (KWA3AlignedPullbackSmooth.alignment_maps_halfSpace d s)]
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal D * g q ∂halfSpaceMeasure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with q hq
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hD q hq)) _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end KWA3UniformGeometryMeasure
