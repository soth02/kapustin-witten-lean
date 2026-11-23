import A3RescaledHolderEquation

noncomputable section
namespace KWA3RescaledHolderNear
open KWTargetPerturbation KWAlignedAugmentedSource KWA1Operator
open KWA3EuclideanCoordinates KWA3HeightForcingLp KWA3HeightSourceRescale
open KWA3LinearHolder KWA3RescaledHolderJets KWA3RescaledHolderEquation
open KWA3ConstantPrincipalRows KWA2QuadraticAlgebra Set
open scoped ContDiff

theorem point_euclidean_bound (z : Point) :
    ‖(WithLp.equiv 2 Point).symm z‖ ≤ 2*‖z‖ := by
  have hsq : ‖(WithLp.equiv 2 Point).symm z‖^2 ≤ 4*‖z‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin 4, ‖z‖^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
      _ = _ := by simp
  nlinarith [norm_nonneg ((WithLp.equiv 2 Point).symm z),norm_nonneg z]

theorem near_normalized_point (p q : Point) (hp : 0 < p 3)
    (hpq : dist p q < p 3/16) : (p 3)⁻¹ • (q-p) ∈ innerBall := by
  have hn : ‖(p 3)⁻¹ • (q-p)‖=dist p q/p 3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),←dist_eq_norm,dist_comm]
    ring
  have hr : dist p q/p 3 < 1/16 := (div_lt_iff₀ hp).mpr (by linarith)
  change ‖(WithLp.equiv 2 Point).symm (((p 3)⁻¹ • (q-p))-0)‖ < 1/8
  rw [sub_zero]
  exact (point_euclidean_bound _).trans_lt (by rw [hn]; linarith)

theorem recenter_inverse (p q : Point) (hp : 0 < p 3) :
    p+(p 3) • ((p 3)⁻¹ • (q-p))=q := by
  rw [smul_smul,mul_inv_cancel₀ (ne_of_gt hp),one_smul]
  abel

/-- A single constant comes only from the named fixed linear estimate.
Every field bound used to estimate its derivative is an actual pointwise
value/coefficient/source bound, and all eight solved rows are retained. -/
theorem rescaled_holder (hlinear : ClassicalLinearHolder) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ B v : Correction, SmoothCorrection B → SmoothCorrection v →
    ∀ p : Point, p ∈ halfSpace → p 3 ≤ 1 → ∀ nu A M F : ℝ,
    0 ≤ nu → 0 ≤ A → 0 ≤ M → 0 ≤ F →
    (∀ z ∈ normalizedBall, augmentedSource B v (p+(p 3) • z)=0) →
    (∀ z ∈ normalizedBall, ‖correctionValue (rescaleCorrection p v) z‖ ≤ A*(p 3)^nu) →
    (∀ z ∈ normalizedBall, ‖(p 3) • physicalCoefficient B (p+(p 3) • z)‖ ≤ M) →
    (∀ z ∈ normalizedBall, ‖rescaledForcing p (physicalForcing B) z‖ ≤ F*(p 3)^nu) →
    ∀ z ∈ innerBall, ∀ z' ∈ innerBall,
      ‖correctionValue (rescaleCorrection p v) z-correctionValue (rescaleCorrection p v) z'‖ ≤
        L*(A+F+M*A+‖bilinear‖*A^2)*(p 3)^nu*(dist z z')^(1/3 : ℝ) := by
  obtain ⟨L,hL,hlinear⟩ := hlinear
  refine ⟨L,hL,?_⟩
  intro B v hB hv p hp hp1 nu A M F hnu hA hM hF he hval hcoef hforce z hz z' hz'
  have hpower : 0 ≤ (p 3)^nu := Real.rpow_nonneg (show 0 ≤ p 3 from le_of_lt hp) _
  have hopen : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  have hj : ∀ w ∈ normalizedBall, ‖physicalLinear 0 (rescaleCorrection p v) w‖ ≤
      (F+M*A+‖bilinear‖*A^2)*(p 3)^nu := by
    intro w hw
    have hpw := (rescaled_height_bounds p w hp hw).1
    exact rescaled_principal_bound B v p w nu A M F hp hp1 hnu hA hM hF
      (((hB _ hpw).differentiableWithinAt (by simp)).differentiableAt (hopen.mem_nhds hpw))
      (((hv _ hpw).differentiableWithinAt (by simp)).differentiableAt (hopen.mem_nhds hpw))
      (he w hw) (hval w hw) (hcoef w hw) (hforce w hw)
  have hh := hlinear (rescaleCorrection p v) (rescale_smooth p hp v hv)
    (A*(p 3)^nu) ((F+M*A+‖bilinear‖*A^2)*(p 3)^nu)
    (by positivity) (by positivity) hval hj z hz z' hz'
  convert hh using 1; ring

theorem raw_near_pair (hlinear : ClassicalLinearHolder) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ B v : Correction, SmoothCorrection B → SmoothCorrection v →
    ∀ p : Point, p ∈ halfSpace → p 3 ≤ 1 → ∀ nu A M F : ℝ,
    0 ≤ nu → 0 ≤ A → 0 ≤ M → 0 ≤ F →
    (∀ z ∈ normalizedBall, augmentedSource B v (p+(p 3) • z)=0) →
    (∀ z ∈ normalizedBall, ‖(p 3) • correctionValue v (p+(p 3) • z)‖ ≤ A*(p 3)^nu) →
    (∀ z ∈ normalizedBall, ‖(p 3) • physicalCoefficient B (p+(p 3) • z)‖ ≤ M) →
    (∀ z ∈ normalizedBall, ‖rescaledForcing p (physicalForcing B) z‖ ≤ F*(p 3)^nu) →
    ∀ q : Point, dist p q < p 3/16 →
      ‖correctionValue v p-correctionValue v q‖ ≤
        L*(A+F+M*A+‖bilinear‖*A^2)*(p 3)^(nu-1)*
          (dist p q/p 3)^(1/3 : ℝ) := by
  obtain ⟨L,hL,hholder⟩ := rescaled_holder hlinear
  refine ⟨L,hL,?_⟩
  intro B v hB hv p hp hp1 nu A M F hnu hA hM hF he hval hcoef hforce q hpq
  have hzero : (0 : Point) ∈ innerBall := by simp [innerBall,euclideanBall]
  have hq := near_normalized_point p q hp hpq
  have hh := hholder B v hB hv p hp hp1 nu A M F hnu hA hM hF he hval hcoef hforce
    0 hzero ((p 3)⁻¹ • (q-p)) hq
  rw [rescale_value,rescale_value,smul_zero,add_zero,recenter_inverse p q hp,←smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hh
  have hdist : dist (0 : Point) ((p 3)⁻¹ • (q-p))=dist p q/p 3 := by
    rw [dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),←dist_eq_norm,dist_comm]
    ring
  rw [hdist] at hh
  have hpow : (p 3)*(p 3)^(nu-1)=(p 3)^nu := by
    calc
      _ = (p 3)^(1 : ℝ)*(p 3)^(nu-1) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hp]; congr 1; ring
  apply (mul_le_mul_left hp).mp
  calc
    _ ≤ L*(A+F+M*A+‖bilinear‖*A^2)*(p 3)^nu*(dist p q/p 3)^(1/3 : ℝ) := hh
    _ = _ := by rw [←hpow]; ring

end KWA3RescaledHolderNear
