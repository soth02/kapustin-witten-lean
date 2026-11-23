import KerRealSpatialPotentialL1Passage1075
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ENNReal ContDiff
namespace KerRealFixedSourceValuePassage1078

/-- Every smooth compactly supported scalar field on `SpatialPoint` admits a nonnegative
uniform supremum bound. -/
theorem exists_nonneg_bound_of_contDiff_hasCompactSupport
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfsupp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : SpatialPoint, |f w| ≤ M := by
  obtain ⟨M, hM⟩ := hfsupp.exists_bound_of_continuous hf.continuous
  have habs : ∀ w : SpatialPoint, |f w| ≤ M := fun w => by
    simpa only [Real.norm_eq_abs] using hM w
  exact ⟨M, (abs_nonneg (f 0)).trans (habs 0), habs⟩

/-- If `K : SpatialPoint → ℝ` is integrable and `f : SpatialPoint → ℝ` is continuous and
uniformly bounded by `M`, then for every `x : SpatialPoint`, `z ↦ K z * f (x - z)` is
integrable with respect to `volume`. -/
theorem integrable_mul_translated_of_bounded
    {K f : SpatialPoint → ℝ} (hK : Integrable K volume)
    (hf : Continuous f) {M : ℝ} (hM : ∀ w : SpatialPoint, |f w| ≤ M)
    (x : SpatialPoint) :
    Integrable (fun z : SpatialPoint => K z * f (x - z)) volume := by
  have hcont : Continuous (fun z : SpatialPoint => f (x - z)) :=
    hf.comp (continuous_const.sub continuous_id)
  have hbdd : ∃ C : ℝ, ∀ z : SpatialPoint, ‖f (x - z)‖ ≤ C :=
    ⟨M, fun z => by rw [Real.norm_eq_abs]; exact hM (x - z)⟩
  have hprod : Integrable (fun z : SpatialPoint => f (x - z) * K z) volume :=
    hK.bdd_mul hcont.aestronglyMeasurable hbdd
  have heq : (fun z : SpatialPoint => K z * f (x - z)) =
      (fun z : SpatialPoint => f (x - z) * K z) := by
    funext z
    exact mul_comm (K z) (f (x - z))
  rwa [heq]

/-- For integrable radial kernels `F, G : SpatialPoint → ℝ` with `∫ |F - G| ≤ B` and a
continuous source `f : SpatialPoint → ℝ` bounded by `M ≥ 0`, the convolution integrals at any
point `x : SpatialPoint` differ by at most `B * M`. -/
theorem abs_integral_sub_mul_translated_le
    {F G f : SpatialPoint → ℝ}
    (hF : Integrable F volume) (hG : Integrable G volume)
    (hf : Continuous f)
    {M B : ℝ} (hM0 : 0 ≤ M) (hM : ∀ w : SpatialPoint, |f w| ≤ M)
    (hL1 : (∫ z : SpatialPoint, |F z - G z| ∂volume) ≤ B)
    (x : SpatialPoint) :
    |(∫ z : SpatialPoint, F z * f (x - z) ∂volume) -
      (∫ z : SpatialPoint, G z * f (x - z) ∂volume)| ≤ B * M := by
  have hF_int : Integrable (fun z : SpatialPoint => F z * f (x - z)) volume :=
    integrable_mul_translated_of_bounded hF hf hM x
  have hG_int : Integrable (fun z : SpatialPoint => G z * f (x - z)) volume :=
    integrable_mul_translated_of_bounded hG hf hM x
  have hFG_abs_int : Integrable (fun z : SpatialPoint => |F z - G z|) volume :=
    (hF.sub' hG).abs
  have hdom_int : Integrable (fun z : SpatialPoint => |F z - G z| * M) volume :=
    hFG_abs_int.mul_const M
  have hpt : ∀ᵐ z : SpatialPoint ∂volume,
      ‖F z * f (x - z) - G z * f (x - z)‖ ≤ |F z - G z| * M := by
    refine Filter.Eventually.of_forall (fun z => ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM (x - z)) (abs_nonneg (F z - G z))
  calc
    |(∫ z : SpatialPoint, F z * f (x - z) ∂volume) -
        (∫ z : SpatialPoint, G z * f (x - z) ∂volume)|
      = |∫ z : SpatialPoint, (F z * f (x - z) - G z * f (x - z)) ∂volume| := by
          rw [← MeasureTheory.integral_sub hF_int hG_int]
    _ = ‖∫ z : SpatialPoint, (F z * f (x - z) - G z * f (x - z)) ∂volume‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ ∫ z : SpatialPoint, |F z - G z| * M ∂volume :=
          MeasureTheory.norm_integral_le_of_norm_le hdom_int hpt
    _ = (∫ z : SpatialPoint, |F z - G z| ∂volume) * M :=
          MeasureTheory.integral_mul_const M (fun z : SpatialPoint => |F z - G z|)
    _ ≤ B * M := mul_le_mul_of_nonneg_right hL1 hM0

/-- Pointwise convolution integrability and quantitative value-level passage for any fixed
continuous source `f : SpatialPoint → ℝ` with an explicit uniform bound `M ≥ 0`. -/
theorem fixed_source_value_passage_of_bound
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : SpatialPoint → ℝ) (hf : Continuous f)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ w : SpatialPoint, |f w| ≤ M)
    (delta : ℝ) (hd : 0 < delta) (hde : delta ≤ epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    ∀ x : SpatialPoint,
      Integrable (fun z => F z * f (x-z)) volume ∧
      Integrable (fun z => G z * f (x-z)) volume ∧
      |(∫ z : SpatialPoint, F z * f (x-z) ∂volume) -
        (∫ z : SpatialPoint, G z * f (x-z) ∂volume)| ≤
          12 * (J / (2*c)) * delta^2 * M := by
  dsimp only
  obtain ⟨_, _, _, _, hF, hG, hL1⟩ :=
    KerRealSpatialPotentialL1Passage1075.spatial_potential_l1_passage
      b hb hn hb0 hsupp c epsilon delta hc he hd hde
  intro x
  refine ⟨integrable_mul_translated_of_bounded hF hf hM x,
    integrable_mul_translated_of_bounded hG hf hM x,
    abs_integral_sub_mul_translated_le hF hG hf hM0 hM hL1 x⟩

theorem fixed_source_value_passage
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfsupp : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ w : SpatialPoint, |f w| ≤ M) ∧
    ∀ delta : ℝ, 0 < delta → delta ≤ epsilon →
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    ∀ x : SpatialPoint,
      Integrable (fun z => F z * f (x-z)) volume ∧
      Integrable (fun z => G z * f (x-z)) volume ∧
      |(∫ z : SpatialPoint, F z * f (x-z) ∂volume) -
        (∫ z : SpatialPoint, G z * f (x-z) ∂volume)| ≤
          12 * (J / (2*c)) * delta^2 * M := by
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound_of_contDiff_hasCompactSupport f hf hfsupp
  refine ⟨M, hM0, hM, fun delta hd hde => ?_⟩
  exact fixed_source_value_passage_of_bound b hb hn hb0 hsupp c epsilon hc he f hf.continuous
    M hM0 hM delta hd hde

/-- Uniform in `x : SpatialPoint` small-`delta` value convergence for the fixed-source
convolution values. -/
theorem fixed_source_values_uniform
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfsupp : HasCompactSupport f) :
    ∀ tau : ℝ, 0 < tau →
    ∃ d : ℝ, 0 < d ∧ ∀ delta : ℝ, 0 < delta → delta ≤ epsilon → delta < d →
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    ∀ x : SpatialPoint,
      |(∫ z : SpatialPoint, F z * f (x-z) ∂volume) -
        (∫ z : SpatialPoint, G z * f (x-z) ∂volume)| < tau := by
  obtain ⟨M, hM0, _, hpass⟩ :=
    fixed_source_value_passage b hb hn hb0 hsupp c epsilon hc he f hf hfsupp
  intro tau htau
  let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
  have hJ0 : 0 ≤ J :=
    KerRealRadialAverageTail1065.cumulative_mass_nonneg b hn 1 zero_le_one
  have hc2 : 0 ≤ 2 * c := by linarith
  have hJc : 0 ≤ J / (2 * c) := div_nonneg hJ0 hc2
  let A : ℝ := 12 * (J / (2 * c)) * M
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hA1 : 0 < A + 1 := by linarith
  refine ⟨min 1 (tau / (A + 1)), lt_min one_pos (div_pos htau hA1), ?_⟩
  intro delta hd hde hdd
  dsimp only
  intro x
  have hbd := (hpass delta hd hde x).2.2
  have hd1 : delta ≤ 1 := le_of_lt (lt_of_lt_of_le hdd (min_le_left 1 (tau / (A + 1))))
  have hdtau : delta < tau / (A + 1) := lt_of_lt_of_le hdd (min_le_right 1 (tau / (A + 1)))
  have hsq : delta ^ 2 ≤ delta := by
    nlinarith
  have hstep1 : 12 * (J / (2 * c)) * delta ^ 2 * M ≤ A * delta := by
    have hcoeff : 0 ≤ 12 * (J / (2 * c)) * M := hA
    calc
      12 * (J / (2 * c)) * delta ^ 2 * M = A * delta ^ 2 := by
        dsimp [A]
        ring
      _ ≤ A * delta := mul_le_mul_of_nonneg_left hsq hcoeff
  have hstep2 : A * delta ≤ (A + 1) * delta := by
    nlinarith
  have hstep3 : (A + 1) * delta < tau := by
    have hmul : (A + 1) * delta < (A + 1) * (tau / (A + 1)) :=
      mul_lt_mul_of_pos_left hdtau hA1
    rwa [mul_div_cancel₀ tau (ne_of_gt hA1)] at hmul
  exact lt_of_le_of_lt (le_trans hbd (le_trans hstep1 hstep2)) hstep3

end KerRealFixedSourceValuePassage1078
