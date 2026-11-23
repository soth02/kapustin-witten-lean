import OperatorConjugation
import MatrixCoordinateDerivatives

/-! Actual coordinate derivatives commute with constant coefficient conjugation.
No singular-domain identification or spectral assertion. -/
noncomputable section
namespace KWActualOperatorConjugation
open KWStaticKWAlgebra KWStaticKWDerivatives KWOperatorConjugation
open KWMatrixCoordinateDerivatives (realDerivatives)

def transform (A : Point → Fields) : Point → Fields := fun p => fields (A p)

theorem derivative_witness (A : Point → Fields) (p : Point) (dA : Jets)
    (h : ∀ axis i k, HasCoordDeriv (fun q => A q i k) p axis (dA axis i k))
    (axis i : Fin 4) (k : Fin 3) :
    HasCoordDeriv (fun q => transform A q i k) p axis (jets dA axis i k) := by
  fin_cases k
  · exact (h axis i 0).neg
  · exact (h axis i 1).neg
  · exact h axis i 2

theorem derivatives_commute (A : Point → Fields) (p : Point)
    (h : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => A q i k) p axis) (p axis)) :
    realDerivatives (transform A) p = jets (realDerivatives A p) := by
  funext axis i k
  exact (derivative_witness A p (realDerivatives A p)
    (fun axis i k => (h axis i k).hasDerivAt) axis i k).deriv

/-- All actual linearized two-form rows, retaining every perturbation component. -/
theorem actual_linearQ (A P : Fields) (a b : Point → Fields) (p : Point)
    (ha : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => a q i k) p axis) (p axis))
    (hb : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => b q i k) p axis) (p axis))
    (i j : Fin 4) :
    linearQ (fields A) (fields P) (transform a p) (transform b p)
      (realDerivatives (transform a) p) (realDerivatives (transform b) p) i j =
      conjugate (linearQ A P (a p) (b p) (realDerivatives a p) (realDerivatives b p) i j) := by
  rw [derivatives_commute a p ha, derivatives_commute b p hb]
  exact linearQ_conjugation A P (a p) (b p) (realDerivatives a p) (realDerivatives b p) i j

theorem actual_linearG (A P : Fields) (a b : Point → Fields) (p : Point)
    (hb : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => b q i k) p axis) (p axis)) :
    linearG (fields A) (fields P) (transform a p) (transform b p)
      (realDerivatives (transform b) p) =
      conjugate (linearG A P (a p) (b p) (realDerivatives b p)) := by
  rw [derivatives_commute b p hb]
  exact linearG_conjugation A P (a p) (b p) (realDerivatives b p)

theorem actual_gaugeS (A P : Fields) (a b : Point → Fields) (p : Point)
    (ha : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => a q i k) p axis) (p axis)) :
    gaugeS (fields A) (fields P) (transform a p) (transform b p)
      (realDerivatives (transform a) p) =
      conjugate (gaugeS A P (a p) (b p) (realDerivatives a p)) := by
  rw [derivatives_commute a p ha]
  exact gaugeS_conjugation A P (a p) (b p) (realDerivatives a p)

private theorem quadratic_derivative (c l q : ℝ) :
    HasDerivAt (fun e : ℝ => c+e*l+(e*e)*q) l 0 := by
  convert ((hasDerivAt_const (0 : ℝ) c).add ((hasDerivAt_id (0 : ℝ)).mul_const l)).add
    (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const q) using 1 <;> simp

def perturb (A a : Point → Fields) (e : ℝ) : Point → Fields := fun p => A p+e • a p

theorem perturb_derivatives (A a : Point → Fields) (p : Point) (e : ℝ)
    (hA : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => A q i k) p axis) (p axis))
    (ha : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => a q i k) p axis) (p axis)) :
    realDerivatives (perturb A a e) p = realDerivatives A p+e • realDerivatives a p := by
  funext axis i k
  exact ((hA axis i k).hasDerivAt.add ((ha axis i k).hasDerivAt.const_mul e)).deriv

/-- Actual first variation along an affine family, using actual spatial derivatives. -/
theorem first_variation_Q (A P a b : Point → Fields) (p : Point)
    (hA : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => A q i k) p axis) (p axis))
    (hP : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => P q i k) p axis) (p axis))
    (ha : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => a q i k) p axis) (p axis))
    (hb : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => b q i k) p axis) (p axis))
    (i j : Fin 4) (k : Fin 3) :
    HasDerivAt (fun e : ℝ => kwRow (perturb A a e p) (perturb P b e p)
      (realDerivatives (perturb A a e) p) (realDerivatives (perturb P b e) p) i j k)
      (linearQ (A p) (P p) (a p) (b p) (realDerivatives a p) (realDerivatives b p) i j k) 0 := by
  have he : (fun e : ℝ => kwRow (perturb A a e p) (perturb P b e p)
      (realDerivatives (perturb A a e) p) (realDerivatives (perturb P b e) p) i j k) =
      (fun e : ℝ => kwRow (A p) (P p) (realDerivatives A p) (realDerivatives P p) i j k +
        e*linearQ (A p) (P p) (a p) (b p) (realDerivatives a p) (realDerivatives b p) i j k +
        (e*e)*kwRow (a p) (b p) 0 0 i j k) := by
    funext e
    rw [perturb_derivatives A a p e hA ha, perturb_derivatives P b p e hP hb]
    exact congrFun (kwRow_expansion (A p) (P p) (a p) (b p) (realDerivatives A p)
      (realDerivatives P p) (realDerivatives a p) (realDerivatives b p) e i j) k
  rw [he]
  exact quadratic_derivative _ _ _

theorem first_variation_G (A P a b : Point → Fields) (p : Point)
    (hP : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => P q i k) p axis) (p axis))
    (hb : ∀ axis i k, DifferentiableAt ℝ (slice (fun q => b q i k) p axis) (p axis))
    (k : Fin 3) :
    HasDerivAt (fun e : ℝ => codivergence (perturb A a e p) (perturb P b e p)
      (realDerivatives (perturb P b e) p) k)
      (linearG (A p) (P p) (a p) (b p) (realDerivatives b p) k) 0 := by
  have he : (fun e : ℝ => codivergence (perturb A a e p) (perturb P b e p)
      (realDerivatives (perturb P b e) p) k) =
      (fun e : ℝ => codivergence (A p) (P p) (realDerivatives P p) k +
        e*linearG (A p) (P p) (a p) (b p) (realDerivatives b p) k +
        (e*e)*codivergence (a p) (b p) 0 k) := by
    funext e
    rw [perturb_derivatives P b p e hP hb]
    exact congrFun (codivergence_expansion (A p) (P p) (a p) (b p)
      (realDerivatives P p) (realDerivatives b p) e) k
  rw [he]
  exact quadratic_derivative _ _ _

end KWActualOperatorConjugation
