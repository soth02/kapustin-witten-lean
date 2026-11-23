import KerRealFiniteWeakRadialTest1067
import KerRealScaledProfileMass1056
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KerRealWeakPoisson1019 MeasureTheory
open KerRealRadialLaplacian1025 KerRealRadialSolve1027
open scoped ContDiff
namespace KerRealScaledWeakConvolution1089

/-- 1D scaled radial profile `h(a, t) = (a^3)⁻¹ * b(t / a^2) / c`. -/
noncomputable def scaledProfile (b : ℝ → ℝ) (c a t : ℝ) : ℝ :=
  (a ^ 3)⁻¹ * b (t / a ^ 2) / c

/-- 1D two-scale difference profile `H(t) = h(epsilon, t) - h(delta, t)`. -/
noncomputable def scaledDiffProfile (b : ℝ → ℝ) (c epsilon delta t : ℝ) : ℝ :=
  scaledProfile b c epsilon t - scaledProfile b c delta t

/-- Global `C^∞` smoothness of `scaledProfile b c a` from `C^∞` smoothness of `b`. -/
theorem contDiff_scaledProfile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c a : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (scaledProfile b c a) := by
  unfold scaledProfile
  exact (contDiff_const.mul (hb.comp (contDiff_id.div_const (a ^ 2)))).div_const c

/-- Global `C^∞` smoothness of `scaledDiffProfile b c epsilon delta` from `C^∞` smoothness of `b`. -/
theorem contDiff_scaledDiffProfile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b) (c epsilon delta : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (scaledDiffProfile b c epsilon delta) :=
  (contDiff_scaledProfile b hb c epsilon).sub (contDiff_scaledProfile b hb c delta)

/-- Inclusive right-tail vanishing of `scaledProfile b c a` on `[a^2, ∞)` for `0 < a`. -/
theorem scaledProfile_eq_zero_of_sq_le
    (b : ℝ → ℝ) (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c a t : ℝ) (ha : 0 < a) (ht : a ^ 2 ≤ t) :
    scaledProfile b c a t = 0 :=
  KerRealScaledWeightedMass1063.scaled_profile_eq_zero_of_sq_le b hbsupport c a t ha ht

/-- Inclusive right-tail vanishing of `scaledDiffProfile b c epsilon delta` on `[epsilon^2, ∞)`
for `0 < delta ≤ epsilon`. -/
theorem scaledDiffProfile_eq_zero_of_sq_le
    (b : ℝ → ℝ) (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta t : ℝ) (he : 0 < epsilon) (hd : 0 < delta) (hde : delta ≤ epsilon)
    (ht : epsilon ^ 2 ≤ t) :
    scaledDiffProfile b c epsilon delta t = 0 := by
  have hdt : delta ^ 2 ≤ t := by nlinarith
  unfold scaledDiffProfile
  rw [scaledProfile_eq_zero_of_sq_le b hbsupport c epsilon t he ht,
    scaledProfile_eq_zero_of_sq_le b hbsupport c delta t hd hdt, sub_self]

/-- Zero `√t`-weighted mass of `scaledDiffProfile b c epsilon delta` on `0..epsilon^2`
from `KerRealScaledWeightedMass1063.scaled_difference_weighted_mass_zero`. -/
theorem scaledDiffProfile_weighted_mass_zero
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) :
    (∫ t in (0 : ℝ)..epsilon ^ 2,
      Real.sqrt t * scaledDiffProfile b c epsilon delta t) = 0 :=
  KerRealScaledWeightedMass1063.scaled_difference_weighted_mass_zero
    b hb hbsupport c epsilon delta hc he hd hde

/-- Conversion of `Metric.closedBall x epsilon ⊆ Omega` to radius `Real.sqrt (epsilon ^ 2)`
for `0 < epsilon`. -/
theorem closedBall_sqrt_sq_subset
    {Omega : Set SpatialPoint} {x : SpatialPoint} {epsilon : ℝ}
    (he : 0 < epsilon) (hball : Metric.closedBall x epsilon ⊆ Omega) :
    Metric.closedBall x (Real.sqrt (epsilon ^ 2)) ⊆ Omega := by
  rwa [Real.sqrt_sq he.le]

/-- Global `C^∞` smoothness of the translated spatial weight `y ↦ scaledProfile b c a (radialQ (x - y))`. -/
theorem contDiff_translated_scaledProfile
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c a : ℝ) (x : SpatialPoint) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun y : SpatialPoint => scaledProfile b c a (radialQ (x - y))) :=
  (contDiff_scaledProfile b hb c a).comp
    (KerRealFiniteWeakRadialTest1067.contDiff_radialQ.comp (contDiff_const.sub contDiff_id))

/-- Topological support of `z ↦ scaledProfile b c a (radialQ z)` is contained in `{z | radialQ z ≤ a^2}`. -/
theorem tsupport_scaledProfile_radialQ_subset
    (b : ℝ → ℝ) (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c a : ℝ) (ha : 0 < a) :
    tsupport (fun z : SpatialPoint => scaledProfile b c a (radialQ z)) ⊆
      {z : SpatialPoint | radialQ z ≤ a ^ 2} := by
  refine closure_minimal ?_ (KerRealRadialSpatialSupport1054.isClosed_sublevel_radialQ (a ^ 2))
  intro z hz
  rw [Function.mem_support] at hz
  change radialQ z ≤ a ^ 2
  by_contra hlt
  push_neg at hlt
  exact hz (scaledProfile_eq_zero_of_sq_le b hbsupport c a (radialQ z) ha hlt.le)

/-- Compact support of the unshifted spatial profile `z ↦ scaledProfile b c a (radialQ z)`. -/
theorem hasCompactSupport_scaledProfile_radialQ
    (b : ℝ → ℝ) (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c a : ℝ) (ha : 0 < a) :
    HasCompactSupport (fun z : SpatialPoint => scaledProfile b c a (radialQ z)) :=
  (KerRealRadialSpatialSupport1054.isCompact_sublevel_radialQ (pow_pos ha 2).le).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_scaledProfile_radialQ_subset b hbsupport c a ha)

/-- Compact support of the translated spatial profile `y ↦ scaledProfile b c a (radialQ (x - y))`. -/
theorem hasCompactSupport_translated_scaledProfile
    (b : ℝ → ℝ) (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c a : ℝ) (ha : 0 < a) (x : SpatialPoint) :
    HasCompactSupport (fun y : SpatialPoint => scaledProfile b c a (radialQ (x - y))) :=
  (hasCompactSupport_scaledProfile_radialQ b hbsupport c a ha).comp_homeomorph
    (Homeomorph.subLeft x)

/-- Topological support of `y ↦ scaledProfile b c a (radialQ (x - y))` is contained in the
Pi sup-norm closed ball `Metric.closedBall x epsilon` whenever `0 < a ≤ epsilon`. -/
theorem tsupport_translated_scaledProfile_subset_closedBall
    (b : ℝ → ℝ) (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon a : ℝ) (he : 0 < epsilon) (ha : 0 < a) (hae : a ≤ epsilon)
    (x : SpatialPoint) :
    tsupport (fun y : SpatialPoint => scaledProfile b c a (radialQ (x - y))) ⊆
      Metric.closedBall x epsilon := by
  have htsupp_eq :
      tsupport (fun y : SpatialPoint => scaledProfile b c a (radialQ (x - y))) =
        (fun y : SpatialPoint => x - y) ⁻¹'
          tsupport (fun z : SpatialPoint => scaledProfile b c a (radialQ z)) := by
    change closure (Function.support ((fun z : SpatialPoint => scaledProfile b c a (radialQ z)) ∘
      ⇑(Homeomorph.subLeft x))) = _
    rw [Function.support_comp_eq_preimage, ← (Homeomorph.subLeft x).preimage_closure]
    rfl
  intro y hy
  rw [htsupp_eq] at hy
  have hz : radialQ (x - y) ≤ a ^ 2 :=
    tsupport_scaledProfile_radialQ_subset b hbsupport c a ha hy
  have hae2 : a ^ 2 ≤ epsilon ^ 2 := by nlinarith
  have hze : radialQ (x - y) ≤ epsilon ^ 2 := hz.trans hae2
  rw [Metric.mem_closedBall, dist_pi_le_iff he.le]
  intro j
  have hj := KerRealRadialSpatialSupport1054.coord_mem_Icc_of_radialQ_le (pow_pos he 2).le hze j
  rw [Real.sqrt_sq he.le] at hj
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_le.mpr ⟨hj.1, hj.2⟩

/-- Pre-splitting y-coordinate integrability of each individual scaled profile product
`y ↦ g y * scaledProfile b c a (radialQ (x - y))` for `0 < a ≤ epsilon`, proved by compact
localization inside `Metric.closedBall x epsilon ⊆ Omega` via
`KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050`. -/
theorem integrable_mul_translated_scaledProfile
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon a : ℝ) (he : 0 < epsilon) (ha : 0 < a) (hae : a ≤ epsilon)
    (x : SpatialPoint) (hball : Metric.closedBall x epsilon ⊆ Omega) :
    Integrable (fun y : SpatialPoint => g y * scaledProfile b c a (radialQ (x - y))) volume :=
  KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050
    Omega hOmega g (fun y : SpatialPoint => scaledProfile b c a (radialQ (x - y))) hg
    (contDiff_translated_scaledProfile b hb c a x).continuous
    (hasCompactSupport_translated_scaledProfile b hbsupport c a ha x)
    ((tsupport_translated_scaledProfile_subset_closedBall b hbsupport c epsilon a he ha hae x).trans hball)

/-- Pointwise involution and multiplication-commutation identity
`w z * f (x - z) = f (x - z) * w (x - (x - z))`. -/
theorem reflected_product_eq
    (f w : SpatialPoint → ℝ) (x : SpatialPoint) :
    (fun z : SpatialPoint => w z * f (x - z)) =
      (fun z : SpatialPoint => f (x - z) * w (x - (x - z))) := by
  funext z
  rw [sub_sub_cancel, mul_comm]

/-- Transport of Bochner `Integrable` along the reflection-translation `y = x - z` on `SpatialPoint`. -/
theorem integrable_reflected_product
    (f w : SpatialPoint → ℝ) (x : SpatialPoint)
    (hf : Integrable (fun y : SpatialPoint => f y * w (x - y)) volume) :
    Integrable (fun z : SpatialPoint => w z * f (x - z)) volume := by
  rw [reflected_product_eq f w x]
  exact hf.comp_sub_left x

/-- Transport of the Bochner integral along the reflection-translation `y = x - z` on `SpatialPoint`. -/
theorem integral_reflected_product
    (f w : SpatialPoint → ℝ) (x : SpatialPoint) :
    (∫ z : SpatialPoint, w z * f (x - z)) =
      ∫ y : SpatialPoint, f y * w (x - y) := by
  rw [congrArg (∫ z : SpatialPoint, · z) (reflected_product_eq f w x)]
  exact integral_sub_left_eq_self (fun y : SpatialPoint => f y * w (x - y)) volume x

/-- Post-substitution z-coordinate integrability of `z ↦ scaledProfile b c a (radialQ z) * g (x - z)`
for `0 < a ≤ epsilon`. -/
theorem integrable_scaledProfile_mul_sub
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon a : ℝ) (he : 0 < epsilon) (ha : 0 < a) (hae : a ≤ epsilon)
    (x : SpatialPoint) (hball : Metric.closedBall x epsilon ⊆ Omega) :
    Integrable (fun z : SpatialPoint => scaledProfile b c a (radialQ z) * g (x - z)) volume :=
  integrable_reflected_product g (fun z : SpatialPoint => scaledProfile b c a (radialQ z)) x
    (integrable_mul_translated_scaledProfile Omega hOmega g hg b hb hbsupport c epsilon a he ha hae x hball)

/-- Exported two-scale subtraction and reflection-transport seam:
`(∫ z, rho epsilon z * g (x - z)) - (∫ z, rho delta z * g (x - z)) = ∫ y, g y * H (radialQ (x - y))`. -/
theorem integral_sub_scaledProfile_mul_sub
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (he : 0 < epsilon) (hd : 0 < delta) (hde : delta ≤ epsilon)
    (x : SpatialPoint) (hball : Metric.closedBall x epsilon ⊆ Omega) :
    (∫ z : SpatialPoint, scaledProfile b c epsilon (radialQ z) * g (x - z)) -
      (∫ z : SpatialPoint, scaledProfile b c delta (radialQ z) * g (x - z)) =
      ∫ y : SpatialPoint, g y * scaledDiffProfile b c epsilon delta (radialQ (x - y)) := by
  have hint_e : Integrable
      (fun y : SpatialPoint => g y * scaledProfile b c epsilon (radialQ (x - y))) volume :=
    integrable_mul_translated_scaledProfile
      Omega hOmega g hg b hb hbsupport c epsilon epsilon he he le_rfl x hball
  have hint_d : Integrable
      (fun y : SpatialPoint => g y * scaledProfile b c delta (radialQ (x - y))) volume :=
    integrable_mul_translated_scaledProfile
      Omega hOmega g hg b hb hbsupport c epsilon delta he hd hde x hball
  rw [integral_reflected_product g (fun z : SpatialPoint => scaledProfile b c epsilon (radialQ z)) x,
    integral_reflected_product g (fun z : SpatialPoint => scaledProfile b c delta (radialQ z)) x,
    ← integral_sub hint_e hint_d]
  refine congrArg (fun f : SpatialPoint → ℝ => ∫ y : SpatialPoint, f y) ?_
  funext y
  exact (mul_sub (g y)
    (scaledProfile b c epsilon (radialQ (x - y)))
    (scaledProfile b c delta (radialQ (x - y)))).symm

theorem scaled_weak_convolution
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (hweak : ∀ phi : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Omega →
      (∫ y : SpatialPoint, g y * lap908 phi y) = ∫ y : SpatialPoint, r y * phi y)
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hbnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hbzero : 0 < b 0)
    (hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (x : SpatialPoint) (hball : Metric.closedBall x epsilon ⊆ Omega) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let rho : ℝ → SpatialPoint → ℝ := fun a z => h a (radialQ z)
    let K : SpatialPoint → ℝ := fun z =>
      radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2) (radialQ z)
    Integrable (fun z => rho epsilon z * g (x-z)) volume ∧
    Integrable (fun z => rho delta z * g (x-z)) volume ∧
    Integrable (fun z => K z * r (x-z)) volume ∧
    ((∫ z : SpatialPoint, rho epsilon z * g (x-z)) -
      (∫ z : SpatialPoint, rho delta z * g (x-z)) =
      ∫ z : SpatialPoint, K z * r (x-z)) := by
  have _ := hbnonneg
  have _ := hbzero
  dsimp only
  let K : SpatialPoint → ℝ := fun z =>
    radialP (scaledDiffProfile b c epsilon delta) (epsilon ^ 2) (radialQ z)
  have htest := KerRealFiniteWeakRadialTest1067.finite_weak_radial_test
    Omega hOmega g r hg hr hweak
    (scaledDiffProfile b c epsilon delta)
    (contDiff_scaledDiffProfile b hb c epsilon delta)
    (epsilon ^ 2) (pow_pos he 2)
    (fun t ht => scaledDiffProfile_eq_zero_of_sq_le b hbsupport c epsilon delta t he hd hde ht)
    (scaledDiffProfile_weighted_mass_zero b hb hbsupport c epsilon delta hc he hd hde)
    x (closedBall_sqrt_sq_subset he hball)
  have hint_e : Integrable
      (fun z : SpatialPoint => scaledProfile b c epsilon (radialQ z) * g (x - z)) volume :=
    integrable_scaledProfile_mul_sub
      Omega hOmega g hg b hb hbsupport c epsilon epsilon he he le_rfl x hball
  have hint_d : Integrable
      (fun z : SpatialPoint => scaledProfile b c delta (radialQ z) * g (x - z)) volume :=
    integrable_scaledProfile_mul_sub
      Omega hOmega g hg b hb hbsupport c epsilon delta he hd hde x hball
  have hint_K : Integrable (fun z : SpatialPoint => K z * r (x - z)) volume :=
    integrable_reflected_product r K x htest.2.2.2.2.2.1
  have heq :
      (∫ z : SpatialPoint, scaledProfile b c epsilon (radialQ z) * g (x - z)) -
        (∫ z : SpatialPoint, scaledProfile b c delta (radialQ z) * g (x - z)) =
        ∫ z : SpatialPoint, K z * r (x - z) := by
    rw [integral_sub_scaledProfile_mul_sub
      Omega hOmega g hg b hb hbsupport c epsilon delta he hd hde x hball,
      integral_reflected_product r K x]
    exact htest.2.2.2.2.2.2
  exact ⟨hint_e, hint_d, hint_K, heq⟩

end KerRealScaledWeakConvolution1089
