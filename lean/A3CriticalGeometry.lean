import A3HeightForcingLp
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace KWA3CriticalGeometry
open KWTargetPerturbation KWA3EuclideanCoordinates KWA3HeightForcingLp
open MeasureTheory Set

def dilationTranslation (p : Point) (h : ℝ) (z : Point) : Point := p+h • z

theorem dilationTranslation_derivative (p : Point) (h : ℝ) (z : Point) :
    HasFDerivAt (dilationTranslation p h)
      (h • ContinuousLinearMap.id ℝ Point) z := by
  exact (h • ContinuousLinearMap.id ℝ Point).hasFDerivAt.const_add p

theorem dilationTranslation_det (p : Point) (h : ℝ) (z : Point) :
    (fderiv ℝ (dilationTranslation p h) z).det = h^4 := by
  rw [(dilationTranslation_derivative p h z).fderiv]
  change LinearMap.det (h • (LinearMap.id : Point →ₗ[ℝ] Point)) = h^4
  simp [LinearMap.det_smul,Point,KWStaticKWDerivatives.Point]

theorem dilationTranslation_injective (p : Point) (h : ℝ) (hh : h ≠ 0) :
    Function.Injective (dilationTranslation p h) := by
  intro a b he
  exact (smul_right_injective _ hh) (add_left_cancel he)

theorem euclidean_smul_norm (h : ℝ) (z : Point) :
    ‖(WithLp.equiv 2 Point).symm (h • z)‖ = |h| * ‖(WithLp.equiv 2 Point).symm z‖ := by
  have he : (WithLp.equiv 2 Point).symm (h • z) =
      h • (WithLp.equiv 2 Point).symm z := rfl
  rw [he,norm_smul,Real.norm_eq_abs]

theorem dilationTranslation_image (p : Point) (h : ℝ) (hh : 0 < h) :
    dilationTranslation p h '' normalizedBall = euclideanBall p (h/4) := by
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    change ‖(WithLp.equiv 2 Point).symm (p+h • z-p)‖ < h/4
    rw [add_sub_cancel_left,euclidean_smul_norm,abs_of_pos hh]
    have hz' : ‖(WithLp.equiv 2 Point).symm z‖ < 1/4 := by
      simpa only [normalizedBall,euclideanBall,mem_setOf_eq,sub_zero] using hz
    nlinarith
  · intro hq
    refine ⟨h⁻¹ • (q-p),?_,?_⟩
    · change ‖(WithLp.equiv 2 Point).symm (h⁻¹ • (q-p)-0)‖ < 1/4
      rw [sub_zero,euclidean_smul_norm,abs_of_pos (inv_pos.mpr hh)]
      change ‖(WithLp.equiv 2 Point).symm (q-p)‖ < h/4 at hq
      have he : h*h⁻¹=1 := mul_inv_cancel₀ hh.ne'
      nlinarith [mul_lt_mul_of_pos_left hq (inv_pos.mpr hh)]
    · simp [dilationTranslation,smul_smul,hh.ne']

end KWA3CriticalGeometry
