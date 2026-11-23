import DiracApproximateIdentity
import Mathlib.Analysis.Convolution

noncomputable section
set_option autoImplicit false
namespace KWWeakPotentialTesting
open KWTargetPerturbation KWDiracKernel MeasureTheory Set Filter
open scoped Topology

def testMass (epsilon : ℝ) (phi : Point → ℝ) (y : Point) : ℝ :=
  ∫ x, regularizedMass epsilon (y - x) * phi x

theorem regularizedMass_nonneg (epsilon : ℝ) (x : Point) :
    0 ≤ regularizedMass epsilon x := by
  unfold regularizedMass denominator
  positivity

theorem regularizedMass_neg (epsilon : ℝ) (x : Point) :
    regularizedMass epsilon (-x) = regularizedMass epsilon x := by
  simp [regularizedMass, denominator]

theorem regularizedMass_sub_swap (epsilon : ℝ) (x y : Point) :
    regularizedMass epsilon (x - y) = regularizedMass epsilon (y - x) := by
  rw [← regularizedMass_neg epsilon (y - x), neg_sub]

theorem testMass_integrable (epsilon : ℝ) (he : 0 < epsilon)
    (phi : Point → ℝ) (hp : Integrable phi) : Integrable (testMass epsilon phi) := by
  have hh := hp.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (regularized_mass_integrable epsilon he)
  convert hh.integral_prod_left using 1
  funext y
  apply integral_congr_ae
  filter_upwards [] with x
  exact mul_comm _ _

theorem testMass_bound (epsilon : ℝ) (he : 0 < epsilon)
    (phi : Point → ℝ) (hp : Continuous phi) (C : ℝ)
    (hC : ∀ x, |phi x| ≤ C) (y : Point) :
    |testMass epsilon phi y| ≤ kernelMass * C := by
  have hm := (regularized_mass_integrable epsilon he).comp_sub_left y
  have hprod := hm.bdd_mul' hp.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hC x))
  calc
    |testMass epsilon phi y| ≤ ∫ x, |regularizedMass epsilon (y-x) * phi x| := by
      exact norm_integral_le_integral_norm (fun x : Point => regularizedMass epsilon (y-x) * phi x)
    _ ≤ ∫ x, regularizedMass epsilon (y-x) * C := by
      apply integral_mono (by simpa only [mul_comm] using hprod.norm) (hm.mul_const C)
      intro x
      dsimp only
      rw [abs_mul, abs_of_nonneg (regularizedMass_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (hC x) (regularizedMass_nonneg _ _)
    _ = kernelMass * C := by
      rw [integral_mul_const, integral_sub_left_eq_self, regularized_mass_integral epsilon he]

/-- Fubini moves the positive mass kernel onto a compact smooth test.
The rough field needs only global L1 integrability. -/
theorem mass_pairing_swap (epsilon : ℝ) (he : 0 < epsilon)
    (w phi : Point → ℝ) (hw : Integrable w) (hp : Continuous phi)
    (hc : HasCompactSupport phi) :
    (∫ x, phi x * (∫ y, regularizedMass epsilon (x-y) * w y)) =
      ∫ y, w y * testMass epsilon phi y := by
  obtain ⟨C, _, hC⟩ := compact_test_bound phi hp hc
  have hbase := hw.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
    (regularized_mass_integrable epsilon he)
  have hprod : Integrable
      (fun p : Point × Point => phi p.1 * (w p.2 * regularizedMass epsilon (p.1-p.2)))
      (volume.prod volume) :=
    hbase.bdd_mul' (hp.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hC p.1))
  calc
    _ = ∫ x, ∫ y, phi x * (w y * regularizedMass epsilon (x-y)) := by
      simp_rw [integral_const_mul]
      congr 1
      funext x
      congr 1
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = ∫ y, ∫ x, phi x * (w y * regularizedMass epsilon (x-y)) :=
      integral_integral_swap hprod
    _ = _ := by
      congr 1
      funext y
      rw [testMass, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [regularizedMass_sub_swap epsilon x y]
      ring

end KWWeakPotentialTesting
