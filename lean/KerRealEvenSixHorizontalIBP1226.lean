import KerRealJoinObjects796
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FinCases

/- WRITTEN SPECIFICATION ONLY. Not compiled, imported, or offered as a theorem.
   Intended future module: KerRealRemainingReconstruction1224.
   Defining Props avoids introducing sorry, an axiom, or an assumed reconstruction.
   The public target's hphi is the explicitly supplied future premise. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealEvenSixHorizontalIBP1226
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

def HorizontalIBP1224 : Prop :=
  ∀ (F : SpatialPoint → PairValue), PairSmooth F →
    ∀ (y : ℝ), 0 < y → ∀ (k : Fin 2) (test : (Fin 2 → ℝ) → ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) test → HasCompactSupport test →
      (∫ q : (Fin 2 → ℝ), pairDerivative F 0 ![q 0,q 1,y] k * test q) =
        -(∫ q : (Fin 2 → ℝ), F ![q 0,q 1,y] k *
          deriv (fun t : ℝ => test ![t,q 1]) (q 0)) ∧
      (∫ q : (Fin 2 → ℝ), pairDerivative F 1 ![q 0,q 1,y] k * test q) =
        -(∫ q : (Fin 2 → ℝ), F ![q 0,q 1,y] k *
          deriv (fun t : ℝ => test ![q 0,t]) (q 1))

theorem smooth_slice (F : SpatialPoint → PairValue) (hF : PairSmooth F)
    (y : ℝ) (hy : 0 < y) (k : Fin 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Fin 2 → ℝ => F ![q 0,q 1,y] k) := by
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : Fin 2 → ℝ => (![q 0,q 1,y] : SpatialPoint)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_apply ℝ ℝ 1
    · exact contDiff_const
  have hopen : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)
  have hp : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : Fin 2 → ℝ => F ![q 0,q 1,y]) := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    exact (hF.contDiffAt (hopen.mem_nhds (by exact hy))).comp q hs.contDiffAt
  exact (EuclideanSpace.proj k).contDiff.comp hp

theorem update_deriv_eq {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (q : Fin n → ℝ) (j : Fin n) :
    deriv (fun t : ℝ => g (Function.update q j t)) (q j) =
      fderiv ℝ g q (Pi.single j (1 : ℝ)) := by
  have hd : DifferentiableAt ℝ g q := (hg.differentiable (by decide)).differentiableAt
  exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq (q j)
    (hasDerivAt_update q j (q j)) (Function.update_eq_self j q).symm).deriv

theorem scalar_ibp (g test : (Fin 2 → ℝ) → ℝ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (ht : ContDiff ℝ (∞ : WithTop ℕ∞) test) (hc : HasCompactSupport test)
    (j : Fin 2) :
    (∫ q, deriv (fun t : ℝ => g (Function.update q j t)) (q j) * test q) =
      -(∫ q, g q * deriv (fun t : ℝ => test (Function.update q j t)) (q j)) := by
  simp_rw [update_deriv_eq g hg, update_deriv_eq test ht]
  let v : Fin 2 → ℝ := Pi.single j 1
  have hdg : Continuous (fun q => fderiv ℝ g q v) :=
    (hg.continuous_fderiv (by decide)).clm_apply continuous_const
  have hdt : Continuous (fun q => fderiv ℝ test q v) :=
    (ht.continuous_fderiv (by decide)).clm_apply continuous_const
  have h1 : Integrable (fun q => fderiv ℝ test q v * g q) :=
    (hdt.mul hg.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).mul_right)
  have h2 : Integrable (fun q => test q * fderiv ℝ g q v) :=
    (ht.continuous.mul hdg).integrable_of_hasCompactSupport hc.mul_right
  have h3 : Integrable (fun q => test q * g q) :=
    (ht.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  simpa only [mul_comm] using
    (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (ht.differentiable (by decide)) (hg.differentiable (by decide)))

theorem pair_axis0 (F : SpatialPoint → PairValue) (q : Fin 2 → ℝ) (y : ℝ) (k : Fin 2) :
    pairDerivative F 0 ![q 0,q 1,y] k =
      deriv (fun t : ℝ => F ![(Function.update q 0 t) 0,
        (Function.update q 0 t) 1,y] k) (q 0) := by
  unfold pairDerivative spatialCoordDeriv
  change deriv (fun t : ℝ => F (Function.update ![q 0,q 1,y] 0 t) k) (q 0) = _
  congr 1
  funext t
  congr 1
  ext i
  fin_cases i <;> simp [Function.update_apply]

theorem pair_axis1 (F : SpatialPoint → PairValue) (q : Fin 2 → ℝ) (y : ℝ) (k : Fin 2) :
    pairDerivative F 1 ![q 0,q 1,y] k =
      deriv (fun t : ℝ => F ![(Function.update q 1 t) 0,
        (Function.update q 1 t) 1,y] k) (q 1) := by
  unfold pairDerivative spatialCoordDeriv
  change deriv (fun t : ℝ => F (Function.update ![q 0,q 1,y] 1 t) k) (q 1) = _
  congr 1
  funext t
  congr 1
  ext i
  fin_cases i <;> simp [Function.update_apply]

theorem update0 (q : Fin 2 → ℝ) (t : ℝ) : Function.update q 0 t = ![t,q 1] := by
  ext i
  fin_cases i <;> simp [Function.update_apply]

theorem update1 (q : Fin 2 → ℝ) (t : ℝ) : Function.update q 1 t = ![q 0,t] := by
  ext i
  fin_cases i <;> simp [Function.update_apply]

theorem horizontal_ibp1226 : HorizontalIBP1224 := by
  intro F hF y hy k test ht hc
  have hg := smooth_slice F hF y hy k
  constructor
  · simp_rw [pair_axis0]
    simpa only [update0] using
      scalar_ibp (fun q => F ![q 0,q 1,y] k) test hg ht hc 0
  · simp_rw [pair_axis1]
    simpa only [update1] using
      scalar_ibp (fun q => F ![q 0,q 1,y] k) test hg ht hc 1

end KerRealEvenSixHorizontalIBP1226

