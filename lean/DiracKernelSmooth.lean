import DiracKernelIdentity
import A3CoreIBP

noncomputable section
namespace KWDiracKernel
open KWTargetPerturbation KWPrincipalSymbol KWTargetEnergy
open KWStaticKWDerivatives (coordDeriv)
open MeasureTheory
open scoped ContDiff

theorem denominator_smooth (epsilon : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (denominator epsilon) := by
  unfold denominator
  exact contDiff_const.add (ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).pow 2))

theorem numerator_smooth (r c : Fin 8) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => numerator x r c) := by
  unfold numerator
  exact ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const)

theorem kernel_smooth (epsilon : ℝ) (he : epsilon ≠ 0) (r c : Fin 8) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => kernel epsilon x r c) := by
  exact (numerator_smooth r c).div ((denominator_smooth epsilon).pow 2)
    (fun x => pow_ne_zero 2 (denominator_pos epsilon he x).ne')

theorem reflection_smooth (f : Point → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (x : Point) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => f (x-y)) :=
  hf.comp (contDiff_const.sub contDiff_id)

theorem reflection_derivative (f : Point → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (x y : Point) (i : Fin 4) :
    coordDeriv (fun z => f (x-z)) y i = -coordDeriv f (x-y) i := by
  change KWA3CoreIBP.D (fun z => f (x-z)) i y = -KWA3CoreIBP.D f i (x-y)
  rw [KWA3CoreIBP.D_eq_fderiv _ (reflection_smooth f hf x),
    KWA3CoreIBP.D_eq_fderiv f hf]
  have hg : HasFDerivAt (fun z : Point => x-z)
      (-ContinuousLinearMap.id ℝ Point) y := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y)
  have hcomp := ((hf.differentiable (by simp) (x-y)).hasFDerivAt.comp y hg).fderiv
  change fderiv ℝ (fun z => f (x-z)) y (coordinateVector i) =
    -fderiv ℝ f (x-y) (coordinateVector i)
  change fderiv ℝ (fun z => f (x-z)) y = _ at hcomp
  rw [hcomp]
  simp

/-- Whole-space integration by parts requires compact support only of the
test factor. The smooth regularized kernel need not have compact support. -/
theorem integral_mul_D_compact_right (f g : Point → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgc : HasCompactSupport g) (i : Fin 4) :
    (∫ p, f p * coordDeriv g p i) =
      -(∫ p, coordDeriv f p i * g p) := by
  have hdf := KWA3CoreIBP.D_smooth f hf i
  have hdg := KWA3CoreIBP.D_smooth g hg i
  have hdc := KWA3CoreIBP.D_compact g hg hgc i
  have h1 : Integrable (fun p => KWA3CoreIBP.D f i p * g p) :=
    (hdf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mono (by intro p hp hz; exact hp (by simp [hz])))
  have h2 : Integrable (fun p => f p * KWA3CoreIBP.D g i p) :=
    (hf.continuous.mul hdg.continuous).integrable_of_hasCompactSupport
      (hdc.mono (by intro p hp hz; exact hp (by simp [hz])))
  have h3 : Integrable (fun p => f p * g p) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hgc.mono (by intro p hp hz; exact hp (by simp [hz])))
  change (∫p,f p*KWA3CoreIBP.D g i p) = -(∫p,KWA3CoreIBP.D f i p*g p)
  rw [KWA3CoreIBP.D_eq_fderiv f hf i] at h1 ⊢
  rw [KWA3CoreIBP.D_eq_fderiv g hg i] at h2 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (hf.differentiable (by simp)) (hg.differentiable (by simp))

/-- The sign in reflection cancels the integration-by-parts sign. -/
theorem reflected_kernel_test (epsilon : ℝ) (he : epsilon ≠ 0)
    (x : Point) (r c : Fin 8) (i : Fin 4) (g : Point → ℝ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hc : HasCompactSupport g) :
    (∫ y, kernel epsilon (x-y) r c * coordDeriv g y i) =
      ∫ y, coordDeriv (fun z => kernel epsilon z r c) (x-y) i * g y := by
  rw [integral_mul_D_compact_right _ g
    (reflection_smooth _ (kernel_smooth epsilon he r c) x) hg hc i]
  simp_rw [reflection_derivative _ (kernel_smooth epsilon he r c),neg_mul]
  rw [integral_neg,neg_neg]

end KWDiracKernel
