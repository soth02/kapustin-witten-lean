import Input3CubeReconstruction
import Input3SmoothTestAdapter
import Input3InfinitePacked

open MeasureTheory Set Input3SmoothPeriodicTests Input3PeriodicCubeFTC
open GmOffDiagSym159 Input3PhysicalKernel CubeOrthogonality1160
open scoped ContDiff BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3SmoothPhysical

def profiles (F : Family) (n : Lattice) (y : ℝ) := coefficient (fun r => F (y,r)) n

theorem reconstruct (F : Family) (hF : ContDiff ℝ ∞ F) (hP : ∀ y, Periodic (fun r => F (y,r))) (y : ℝ) (r : Space) :
    Input3InfiniteGreen.horizontal (fun n => profiles F n y) r = F (y,r) := by
  obtain ⟨C,_,hb⟩ := uniform_profiles F hF hP y y 5
  have hs : Summable (coefficient (fun x => F (y,x))) := by
    apply Summable.of_norm_bounded _ (Input3HRWeights.weight_summable.mul_left C)
    intro n
    have hi := (hb y ⟨le_rfl,le_rfl⟩ n).1
    change _ ≤ C * weight n ^ (-5 : ℤ)
    simpa [div_eq_mul_inv] using hi
  exact (Input3CubeTorus.cube_reconstruction _ (hF.continuous.comp (continuous_const.prodMk continuous_id))
    (hP y) hs r).tsum_eq

/-- Literal inner integral against the actual test supplied by the caller. -/
def read (i : Fin 5) (F : Family) (y s : ℝ) (k l : Fin 24) : ℂ :=
  ∫ r in Q 3, F (y,r) * readout i y s k l r

theorem derivative_read (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun r => F (y,r))) (s : ℝ) (k l : Fin 24) :
    Input3InfiniteGreen.derivativeRead (profiles F) s k l =
      (fun y => read 0 (heightDerivative F) y s k l) := by
  funext y
  unfold Input3InfiniteGreen.derivativeRead read
  simp_rw [reconstruct F hF hP]
  simp_rw [(hasDerivAt_height F hF _ _).deriv]

theorem original_read (i : Fin 5) (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun r => F (y,r))) (y s : ℝ) (k l : Fin 24) :
    Input3InfiniteGreen.read i (fun n => profiles F n y) y s k l = read i F y s k l := by
  unfold Input3InfiniteGreen.read read
  simp_rw [reconstruct F hF hP]

/-- The diagonal jump against an arbitrary smooth period-six test on interior height
intervals. Both height integrands are integrable, including across the source height. -/
theorem green {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    (F : Family) (hF : ContDiff ℝ ∞ F) (hP : ∀ y, Periodic (fun r => F (y,r)))
    (hFa : ∀ r, F (a,r) = 0) (hFb : ∀ r, F (b,r) = 0) (k l : Fin 24) :
    IntervalIntegrable (fun y => read 0 (heightDerivative F) y s k l) volume a b ∧
    IntervalIntegrable (fun y => ((y⁻¹ : ℝ) : ℂ) * read 4 F y s k l) volume a b ∧
    -(∫ y in a..b, read 0 (heightDerivative F) y s k l) =
      (∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * read 4 F y s k l) + (1 : M24) k l * F (s,0) := by
  obtain ⟨A,hA⟩ := test F hF hP a b hFa hFb
  have T : Input3InfiniteGreen.Test a b (profiles F) A := hA
  have H := Input3InfiniteGreen.green ha has hsb hb T k l
  simpa only [derivative_read F hF hP, original_read 4 F hF hP, reconstruct F hF hP] using H

theorem inner_integrable {a s b y : ℝ} (ha : 0 < a) (hb : b < 4) (hy : y ∈ Ioo a b)
    (hs : s ∈ Ioo a b) (hne : y ≠ s) (F : Family) (hF : ContDiff ℝ ∞ F)
    (hP : ∀ y, Periodic (fun r => F (y,r))) (hFa : ∀ r, F (a,r) = 0)
    (hFb : ∀ r, F (b,r) = 0) (k l : Fin 24) :
    IntegrableOn (fun r => heightDerivative F (y,r) * readout 0 y s k l r) (Q 3) ∧
    IntegrableOn (fun r => F (y,r) * readout 4 y s k l r) (Q 3) := by
  obtain ⟨A,hA⟩ := test F hF hP a b hFa hFb
  have T : Input3InfiniteGreen.Test a b (profiles F) A := hA
  have H := T.inner_integrals ha hb hy hs hne k l
  simp_rw [reconstruct F hF hP, (hasDerivAt_height F hF _ _).deriv] at H
  exact H

end Input3SmoothPhysical
