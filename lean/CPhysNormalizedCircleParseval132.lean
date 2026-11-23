import CPhysData
import Mathlib.Analysis.Fourier.AddCircle

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysNormalizedCircleParseval132
theorem normalized_circle_parseval
    (f : C(AddCircle (2 * Real.pi), ℂ)) :
    (∑' n : ℤ, ENNReal.ofReal
      (‖(KWCPhys363.fourierNormalization : ℂ) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          KWCPhys363.phase (-n) φ * f (φ : AddCircle (2 * Real.pi)))‖ ^ 2)) =
      ∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (‖f (φ : AddCircle (2 * Real.pi))‖ ^ 2) := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  haveI : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨hpos⟩
  -- physical coefficient = sqrt(2π) • library (Haar-average) coefficient
  have hcoef : ∀ n : ℤ, (KWCPhys363.fourierNormalization : ℂ) *
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        KWCPhys363.phase (-n) φ * f (φ : AddCircle (2 * Real.pi))) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourierCoeff f n := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral f n 0, zero_add]
    have hint : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        KWCPhys363.phase (-n) φ * f (φ : AddCircle (2 * Real.pi))) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          fourier (T := 2 * Real.pi) (-n) (x : AddCircle (2 * Real.pi)) • f x := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [smul_eq_mul]
      rw [fourier_coe_apply]
      congr 1
      unfold KWCPhys363.phase
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring
    have hs2 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt hpos.le
    have hspos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 hpos
    have hr : KWCPhys363.fourierNormalization =
        Real.sqrt (2 * Real.pi) * (1 / (2 * Real.pi)) := by
      unfold KWCPhys363.fourierNormalization
      rw [← hs2]
      field_simp
    rw [hint, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← hr]
  have hnorm : ∀ n : ℤ,
      ‖((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * fourierCoeff f n‖ ^ 2 =
        2 * Real.pi * ‖fourierCoeff f n‖ ^ 2 := by
    intro n
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hpos.le]
  -- library Parseval for the L² representative of f
  have hsum : Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) := by
    have h := (lp.memℓp (fourierBasis.repr
      (ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) ℂ f))).summable
      (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    simp only [fourierBasis_repr, fourierCoeff_toLp] at h
    refine h.congr fun n => ?_
    norm_num
  have hpars : ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 =
      ∫ t : AddCircle (2 * Real.pi), ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have h := tsum_sq_fourierCoeff
      (ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle (2 * Real.pi) _) ℂ f)
    simp only [fourierCoeff_toLp] at h
    rw [h]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (E := ℂ)
      (@AddCircle.haarAddCircle (2 * Real.pi) _) f] with t ht
    rw [ht]
  have hcont : Continuous (fun t : AddCircle (2 * Real.pi) => ‖f t‖ ^ 2) :=
    (continuous_norm.comp f.continuous).pow 2
  have hint : Integrable (fun t : AddCircle (2 * Real.pi) => ‖f t‖ ^ 2) AddCircle.haarAddCircle :=
    hcont.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  -- left side
  simp_rw [hcoef, hnorm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.mul_left _),
    tsum_mul_left, hpars]
  -- right side: interval → circle → normalized Haar
  have hpre := AddCircle.lintegral_preimage (2 * Real.pi) 0
    (fun x : AddCircle (2 * Real.pi) => ENNReal.ofReal (‖f x‖ ^ 2))
  rw [zero_add] at hpre
  rw [hpre, AddCircle.volume_eq_smul_haarAddCircle, lintegral_smul_measure,
    ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => by positivity),
    smul_eq_mul, ← ENNReal.ofReal_mul hpos.le]
end CPhysNormalizedCircleParseval132
