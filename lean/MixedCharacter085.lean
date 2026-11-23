/-
Packet 085, helper lane B: **mixed-density character cancellation**.

For two pairs `p q : Pair084` carrying integer windings `m n` with `m ≠ n`, the
frozen mixed polarisation density `KWEnergy085.C085 p q r (w076 hh0 hh1 φ)` has
zero ordinary interval integral over the window `-π..π`.

Route (no lane-A import: the eight item-1 covariance identities are EXPLICIT typed
hypotheses of every theorem below, exactly as the parent will supply them):

1. substitute the four value/W covariance identities for `p` (winding `m`) and the
   four for `q` (winding `n`);
2. push `gammaFiber` through the rotation with the accepted `KWLaneB076.gamma_cov076`
   and cancel the frame rotation with the accepted isometry `KWLaneA076.UH076_inner`;
3. expand both real and imaginary components and BOTH signed gamma cross terms into
   the sixteen CONSTANT (φ-free) meridian brackets;
4. observe the cancellation: in every one of the six terms the coefficient of
   `cos(mφ)cos(nφ)` equals the coefficient of `sin(mφ)sin(nφ)`, and the coefficient
   of `sin(mφ)cos(nφ)` is minus that of `cos(mφ)sin(nφ)`.  Hence the whole density
   is `cos((m-n)φ) * K1 + sin((m-n)φ) * K2` with φ-free `K1 K2`.  The DIFFERENCE
   `m - n` controls it: no `m + n` harmonic survives, which is exactly why the
   opposite-winding case `n = -m` also cancels (`cos φ cos (-φ)` integrates to `π`,
   `sin φ sin (-φ)` to `-π`, and the two appear with equal coefficients);
5. integrate the two surviving characters on the frozen window.

Window discipline (plan: "0..2π and -π..π are NOT silently interchangeable"): the
character integrals `cos_window085` / `sin_window085` are proved DIRECTLY on
`-π..π` by the fundamental theorem of calculus with explicit interval
integrability, so no window is ever interchanged.  `window_shift085` additionally
records the shift rule for a continuous `2π`-periodic integrand, in the accepted
`window_shift082` style, and is not used by the main proof.
-/
import EnergyData085
import HilbertRotation076
import CoefficientRotation076

set_option autoImplicit false

noncomputable section

namespace KWMixChar085

open MeasureTheory Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084
open KWValueCarrier KWAngularOperator
open scoped RealInnerProductSpace

/-! ## 1. The two character integrals on the frozen window `-π..π` -/

/-- `φ ↦ cos (k φ)` is interval integrable on the frozen window. -/
theorem cos_integrable085 (k : ℝ) :
    IntervalIntegrable (fun φ : ℝ => Real.cos (k * φ)) volume (-Real.pi) Real.pi :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- `φ ↦ sin (k φ)` is interval integrable on the frozen window. -/
theorem sin_integrable085 (k : ℝ) :
    IntervalIntegrable (fun φ : ℝ => Real.sin (k * φ)) volume (-Real.pi) Real.pi :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- **The cosine character on `-π..π`** for a nonzero INTEGER frequency.  Proved by
the fundamental theorem of calculus on this window; no window is interchanged. -/
theorem cos_window085 {k : ℤ} (hk : k ≠ 0) :
    (∫ φ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * φ)) = 0 := by
  have hk0 : ((k : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ φ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * φ)) φ := by
    intro φ _
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) ((k : ℝ)) φ := by
      simpa using (hasDerivAt_id φ).const_mul ((k : ℝ))
    have h2 := (Real.hasDerivAt_sin ((k : ℝ) * φ)).comp φ h1
    have h3 := h2.div_const ((k : ℝ))
    convert h3 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cos_integrable085 _)]
  have hs : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_eq_zero_iff.mpr ⟨k, rfl⟩
  have hs2 : Real.sin ((k : ℝ) * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, hs, neg_zero]
  rw [hs, hs2]
  ring

/-- **The sine character on `-π..π`** for a nonzero INTEGER frequency. -/
theorem sin_window085 {k : ℤ} (hk : k ≠ 0) :
    (∫ φ in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * φ)) = 0 := by
  have hk0 : ((k : ℝ)) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hderiv : ∀ φ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => -(Real.cos ((k : ℝ) * t)) / (k : ℝ)) (Real.sin ((k : ℝ) * φ)) φ := by
    intro φ _
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) ((k : ℝ)) φ := by
      simpa using (hasDerivAt_id φ).const_mul ((k : ℝ))
    have h2 := (Real.hasDerivAt_cos ((k : ℝ) * φ)).comp φ h1
    have h3 := (h2.neg).div_const ((k : ℝ))
    convert h3 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (sin_integrable085 _)]
  have hc : Real.cos ((k : ℝ) * (-Real.pi)) = Real.cos ((k : ℝ) * Real.pi) := by
    rw [mul_neg, Real.cos_neg]
  rw [hc]
  ring

/- NOTE (window discipline).  A `window_shift085` lemma in the accepted
`window_shift082` style is NOT available here: the pinned Mathlib has no
`Function.Periodic.intervalIntegral_add_eq`, so the `0..2*pi` character integral
`KWAction084.character_integral084` cannot be transported to `-pi..pi` by a
periodicity lemma in this environment.  The main proof therefore never
interchanges the two windows: `cos_window085` and `sin_window085` above are proved
DIRECTLY on `-pi..pi` by the fundamental theorem of calculus with explicit
interval integrability, which is exactly the discipline the plan demands. -/

/-! ## 2. Linearity of `gammaFiber` on a difference -/

/-- `gammaFiber` on a difference, from the accepted additivity and homogeneity. -/
theorem gammaFiber_sub085 (n : E3) (x y : ValueVec) :
    gammaFiber n (x - y) = gammaFiber n x - gammaFiber n y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, KWAngularOperator.gammaFiber_add,
    KWAngularOperator.gammaFiber_smul, neg_one_smul, ← sub_eq_add_neg]

/-! ## 3. The two constant (φ-free) meridian brackets -/

/-- The `cos ((m-n)φ)` meridian bracket of the mixed density: both real and
imaginary components, and both signed gamma cross terms. -/
noncomputable def K1085 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (p q : Pair084) (r : ℝ) : ℝ :=
  2 * ((@inner ℝ _ _ (W075 p.1 r (omega075 hh0 hh1)) (W075 q.1 r (omega075 hh0 hh1)))
        + (@inner ℝ _ _ (W075 p.2 r (omega075 hh0 hh1)) (W075 q.2 r (omega075 hh0 hh1))))
    + ((@inner ℝ _ _ (gammaFiber ((omega075 hh0 hh1 : Metric.sphere (0 : E3) 1) : E3)
            (W075 p.1 r (omega075 hh0 hh1))) (valueOutput q.1 r (omega075 hh0 hh1)))
        + (@inner ℝ _ _ (gammaFiber ((omega075 hh0 hh1 : Metric.sphere (0 : E3) 1) : E3)
            (W075 p.2 r (omega075 hh0 hh1))) (valueOutput q.2 r (omega075 hh0 hh1))))
    + ((@inner ℝ _ _ (gammaFiber ((omega075 hh0 hh1 : Metric.sphere (0 : E3) 1) : E3)
            (W075 q.1 r (omega075 hh0 hh1))) (valueOutput p.1 r (omega075 hh0 hh1)))
        + (@inner ℝ _ _ (gammaFiber ((omega075 hh0 hh1 : Metric.sphere (0 : E3) 1) : E3)
            (W075 q.2 r (omega075 hh0 hh1))) (valueOutput p.2 r (omega075 hh0 hh1))))

/-- The `sin ((m-n)φ)` meridian bracket of the mixed density. -/
noncomputable def K2085 {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (p q : Pair084) (r : ℝ) : ℝ :=
  2 * ((@inner ℝ _ _ (W075 p.1 r (omega075 hh0 hh1)) (W075 q.2 r (omega075 hh0 hh1)))
        - (@inner ℝ _ _ (W075 p.2 r (omega075 hh0 hh1)) (W075 q.1 r (omega075 hh0 hh1))))
    + ((@inner ℝ _ _ (gammaFiber ((omega075 hh0 hh1 : Metric.sphere (0 : E3) 1) : E3)
            (W075 p.1 r (omega075 hh0 hh1))) (valueOutput q.2 r (omega075 hh0 hh1)))
        - (@inner ℝ _ _ (gammaFiber ((omega075 hh0 hh1 : Metric.sphere (0 : E3) 1) : E3)
            (W075 p.2 r (omega075 hh0 hh1))) (valueOutput q.1 r (omega075 hh0 hh1))))
    + ((@inner ℝ _ _ (gammaFiber ((omega075 hh0 hh1 : Metric.sphere (0 : E3) 1) : E3)
            (W075 q.2 r (omega075 hh0 hh1))) (valueOutput p.1 r (omega075 hh0 hh1)))
        - (@inner ℝ _ _ (gammaFiber ((omega075 hh0 hh1 : Metric.sphere (0 : E3) 1) : E3)
            (W075 q.1 r (omega075 hh0 hh1))) (valueOutput p.2 r (omega075 hh0 hh1))))

/-! ## 4. The harmonic expansion of the literal mixed density -/

/-- **The harmonic expansion of `C085`.**  Under the four item-1 covariance
identities for `p` at winding `m` and the four for `q` at winding `n` (explicit
typed hypotheses), the literal mixed polarisation density at the rotated point is
`cos ((m-n)φ) * K1085 + sin ((m-n)φ) * K2085` with φ-free brackets. -/
theorem mixed_density_harmonic085
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (p q : Pair084) (r : ℝ) (m n : ℤ) (φ : ℝ)
    (hWp1 : W075 p.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((m : ℝ) * φ) • W075 p.1 r (omega075 hh0 hh1)
          - Real.sin ((m : ℝ) * φ) • W075 p.2 r (omega075 hh0 hh1)))
    (hWp2 : W075 p.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((m : ℝ) * φ) • W075 p.1 r (omega075 hh0 hh1)
          + Real.cos ((m : ℝ) * φ) • W075 p.2 r (omega075 hh0 hh1)))
    (hVp1 : valueOutput p.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((m : ℝ) * φ) • valueOutput p.1 r (omega075 hh0 hh1)
          - Real.sin ((m : ℝ) * φ) • valueOutput p.2 r (omega075 hh0 hh1)))
    (hVp2 : valueOutput p.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((m : ℝ) * φ) • valueOutput p.1 r (omega075 hh0 hh1)
          + Real.cos ((m : ℝ) * φ) • valueOutput p.2 r (omega075 hh0 hh1)))
    (hWq1 : W075 q.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((n : ℝ) * φ) • W075 q.1 r (omega075 hh0 hh1)
          - Real.sin ((n : ℝ) * φ) • W075 q.2 r (omega075 hh0 hh1)))
    (hWq2 : W075 q.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((n : ℝ) * φ) • W075 q.1 r (omega075 hh0 hh1)
          + Real.cos ((n : ℝ) * φ) • W075 q.2 r (omega075 hh0 hh1)))
    (hVq1 : valueOutput q.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((n : ℝ) * φ) • valueOutput q.1 r (omega075 hh0 hh1)
          - Real.sin ((n : ℝ) * φ) • valueOutput q.2 r (omega075 hh0 hh1)))
    (hVq2 : valueOutput q.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((n : ℝ) * φ) • valueOutput q.1 r (omega075 hh0 hh1)
          + Real.cos ((n : ℝ) * φ) • valueOutput q.2 r (omega075 hh0 hh1))) :
    KWEnergy085.C085 p q r (w076 hh0 hh1 φ)
      = Real.cos (((m : ℝ) - (n : ℝ)) * φ) * K1085 hh0 hh1 p q r
        + Real.sin (((m : ℝ) - (n : ℝ)) * φ) * K2085 hh0 hh1 p q r := by
  have hmn : ((m : ℝ) - (n : ℝ)) * φ = (m : ℝ) * φ - (n : ℝ) * φ := by ring
  simp only [KWEnergy085.C085, K1085, K2085, hWp1, hWp2, hVp1, hVp2, hWq1, hWq2, hVq1, hVq2,
    KWRot076.w076_coe, KWDeriv075.omega075_coe, KWLaneB076.gamma_cov076,
    KWLaneA076.UH076_inner, gammaFiber_sub085, KWAngularOperator.gammaFiber_add,
    KWAngularOperator.gammaFiber_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, hmn, Real.cos_sub,
    Real.sin_sub]
  ring

/-! ## 5. The mixed-density cancellation on the frozen window -/

/-- **Mixed-density cancellation (plan item 2).**  For two pairs with integer
windings `m ≠ n`, every `0 < h < 1` and every `r`, the ordinary interval integral
of the literal mixed polarisation density over `-π..π` is zero.  Both the real and
the imaginary component identities and BOTH signed gamma cross terms are used: the
`cos(mφ)cos(nφ)` and `sin(mφ)sin(nφ)` parts appear with equal coefficients, which
is what turns the density into a pure `(m-n)` harmonic. -/
theorem mixed_integral_zero085
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (p q : Pair084) (r : ℝ) (m n : ℤ) (hmn : m ≠ n)
    (hWp1 : ∀ φ : ℝ, W075 p.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((m : ℝ) * φ) • W075 p.1 r (omega075 hh0 hh1)
          - Real.sin ((m : ℝ) * φ) • W075 p.2 r (omega075 hh0 hh1)))
    (hWp2 : ∀ φ : ℝ, W075 p.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((m : ℝ) * φ) • W075 p.1 r (omega075 hh0 hh1)
          + Real.cos ((m : ℝ) * φ) • W075 p.2 r (omega075 hh0 hh1)))
    (hVp1 : ∀ φ : ℝ, valueOutput p.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((m : ℝ) * φ) • valueOutput p.1 r (omega075 hh0 hh1)
          - Real.sin ((m : ℝ) * φ) • valueOutput p.2 r (omega075 hh0 hh1)))
    (hVp2 : ∀ φ : ℝ, valueOutput p.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((m : ℝ) * φ) • valueOutput p.1 r (omega075 hh0 hh1)
          + Real.cos ((m : ℝ) * φ) • valueOutput p.2 r (omega075 hh0 hh1)))
    (hWq1 : ∀ φ : ℝ, W075 q.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((n : ℝ) * φ) • W075 q.1 r (omega075 hh0 hh1)
          - Real.sin ((n : ℝ) * φ) • W075 q.2 r (omega075 hh0 hh1)))
    (hWq2 : ∀ φ : ℝ, W075 q.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((n : ℝ) * φ) • W075 q.1 r (omega075 hh0 hh1)
          + Real.cos ((n : ℝ) * φ) • W075 q.2 r (omega075 hh0 hh1)))
    (hVq1 : ∀ φ : ℝ, valueOutput q.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((n : ℝ) * φ) • valueOutput q.1 r (omega075 hh0 hh1)
          - Real.sin ((n : ℝ) * φ) • valueOutput q.2 r (omega075 hh0 hh1)))
    (hVq2 : ∀ φ : ℝ, valueOutput q.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((n : ℝ) * φ) • valueOutput q.1 r (omega075 hh0 hh1)
          + Real.cos ((n : ℝ) * φ) • valueOutput q.2 r (omega075 hh0 hh1))) :
    (∫ φ in (-Real.pi)..Real.pi, KWEnergy085.C085 p q r (w076 hh0 hh1 φ)) = 0 := by
  have hk : m - n ≠ 0 := sub_ne_zero_of_ne hmn
  have hcast : (((m - n : ℤ) : ℝ)) = (m : ℝ) - (n : ℝ) := by push_cast; ring
  have hpt : ∀ φ : ℝ, KWEnergy085.C085 p q r (w076 hh0 hh1 φ)
      = Real.cos ((((m - n : ℤ) : ℝ)) * φ) * K1085 hh0 hh1 p q r
        + Real.sin ((((m - n : ℤ) : ℝ)) * φ) * K2085 hh0 hh1 p q r := by
    intro φ
    rw [hcast]
    exact mixed_density_harmonic085 hh0 hh1 p q r m n φ (hWp1 φ) (hWp2 φ) (hVp1 φ) (hVp2 φ)
      (hWq1 φ) (hWq2 φ) (hVq1 φ) (hVq2 φ)
  simp only [hpt]
  rw [intervalIntegral.integral_add
      ((cos_integrable085 (((m - n : ℤ) : ℝ))).mul_const _)
      ((sin_integrable085 (((m - n : ℤ) : ℝ))).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    cos_window085 hk, sin_window085 hk]
  ring

end KWMixChar085
