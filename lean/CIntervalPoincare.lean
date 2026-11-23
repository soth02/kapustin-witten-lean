import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # The one-dimensional cell-average (Poincaré) inequality

This is the **elementary building block** of `BoxCellAverageBound`, proved here
in full for a smooth real function on a bounded interval:

`∫_{[α,β)} (g - avg g)² ≤ (β-α)² ∫_{[α,β)} (g')²`.

The proof is the honest one and uses no Sobolev library:

* the fundamental theorem of calculus gives `g x - g y = ∫_y^x g'`, hence the
  uniform bound `|g x - g y| ≤ ∫_{(α,β]} |g'|` for `x, y` in the cell;
* averaging in `y` turns that into `|g x - avg g| ≤ ∫_{(α,β]} |g'|`;
* the Cauchy–Schwarz step `(∫ |g'|)² ≤ (β-α) ∫ (g')²` is obtained from the
  nonnegativity of `∫ ((β-α)|g'| - ∫|g'|)²`, i.e. from the variance, so that no
  Hölder API is needed;
* squaring and integrating in `x` gives the stated bound.

Both factors of the final constant are visible: the length factor `(β-α)²`
and the derivative integral.  Deleting the derivative term makes the statement
false (`CInteriorControls.not_boxCellAverageBoundNoGradient`).
-/

noncomputable section
set_option maxHeartbeats 1000000
namespace KWCIntervalPoincare

open MeasureTheory Set Filter intervalIntegral
open scoped ContDiff Topology

/-- Continuous functions are integrable on any subset of a compact interval. -/
theorem intOn {α β : ℝ} (f : ℝ → ℝ) (hf : Continuous f) {s : Set ℝ} (hs : s ⊆ Icc α β) :
    IntegrableOn f s volume :=
  (hf.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set hs

theorem volume_real_Ioc {a b : ℝ} (h : a ≤ b) : volume.real (Ioc a b) = b - a := by
  rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

theorem volume_real_Ico {a b : ℝ} (h : a ≤ b) : volume.real (Ico a b) = b - a := by
  rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]

theorem restrict_Ico_Ioc (a b : ℝ) :
    (volume : Measure ℝ).restrict (Ico a b) = (volume : Measure ℝ).restrict (Ioc a b) :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc

/-! ## The Cauchy–Schwarz step, from the variance -/

/-- The arithmetic core of Cauchy–Schwarz: nonnegativity of the variance. -/
theorem sq_le_of_variance {L P S : ℝ} (hL : 0 < L)
    (h : 0 ≤ L ^ 2 * S - (2 * L * P) * P + P ^ 2 * L) : P ^ 2 ≤ L * S := by
  nlinarith [h, hL]

/-- `(∫ u)² ≤ (b-a) ∫ u²` for a continuous `u` on `(a, b]`. -/
theorem sq_integral_le (u : ℝ → ℝ) (hu : Continuous u) {a b : ℝ} (hab : a < b) :
    (∫ t in Ioc a b, u t) ^ 2 ≤ (b - a) * ∫ t in Ioc a b, (u t) ^ 2 := by
  have hsub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have hu1 : IntegrableOn u (Ioc a b) volume := intOn u hu hsub
  have hu2 : IntegrableOn (fun t => (u t) ^ 2) (Ioc a b) volume := intOn _ (hu.pow 2) hsub
  set P : ℝ := ∫ t in Ioc a b, u t with hPdef
  set S : ℝ := ∫ t in Ioc a b, (u t) ^ 2 with hSdef
  have hcst : IntegrableOn (fun _ : ℝ => P ^ 2) (Ioc a b) volume :=
    intOn _ continuous_const hsub
  refine sq_le_of_variance (L := b - a) (by linarith) ?_
  have heq : ∀ t : ℝ, ((b - a) * u t - P) ^ 2
      = (b - a) ^ 2 * (u t) ^ 2 - (2 * (b - a) * P) * u t + P ^ 2 := fun t => by ring
  have e1 : (∫ t in Ioc a b, ((b - a) * u t - P) ^ 2)
      = ∫ t in Ioc a b, ((b - a) ^ 2 * (u t) ^ 2 - (2 * (b - a) * P) * u t + P ^ 2) :=
    integral_congr_ae (Filter.Eventually.of_forall heq)
  have e2 : (∫ t in Ioc a b, ((b - a) ^ 2 * (u t) ^ 2 - (2 * (b - a) * P) * u t + P ^ 2))
      = (∫ t in Ioc a b, ((b - a) ^ 2 * (u t) ^ 2 - (2 * (b - a) * P) * u t))
        + ∫ t in Ioc a b, (P ^ 2 : ℝ) :=
    integral_add ((hu2.const_mul _).sub (hu1.const_mul _)) hcst
  have e3 : (∫ t in Ioc a b, ((b - a) ^ 2 * (u t) ^ 2 - (2 * (b - a) * P) * u t))
      = (∫ t in Ioc a b, (b - a) ^ 2 * (u t) ^ 2)
        - ∫ t in Ioc a b, (2 * (b - a) * P) * u t :=
    integral_sub (hu2.const_mul _) (hu1.const_mul _)
  have e4 : (∫ t in Ioc a b, (b - a) ^ 2 * (u t) ^ 2) = (b - a) ^ 2 * S :=
    integral_const_mul _ _
  have e5 : (∫ t in Ioc a b, (2 * (b - a) * P) * u t) = (2 * (b - a) * P) * P :=
    integral_const_mul _ _
  have e6 : (∫ t in Ioc a b, (P ^ 2 : ℝ)) = P ^ 2 * (b - a) := by
    rw [setIntegral_const, volume_real_Ioc (le_of_lt hab), smul_eq_mul, mul_comm]
  have hnn : (0 : ℝ) ≤ ∫ t in Ioc a b, ((b - a) * u t - P) ^ 2 :=
    integral_nonneg fun t => sq_nonneg _
  rw [e1, e2, e3, e4, e5, e6] at hnn
  exact hnn

/-! ## The one-dimensional cell-average inequality -/

/-- **The one-dimensional elementary box inequality.** -/
theorem interval_cell_average (g : ℝ → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    {a b : ℝ} (hab : a < b) :
    (∫ x in Ico a b, (g x - (b - a)⁻¹ * ∫ y in Ico a b, g y) ^ 2)
      ≤ (b - a) ^ 2 * ∫ x in Ico a b, (deriv g x) ^ 2 := by
  have hLpos : (0 : ℝ) < b - a := by linarith
  have hgd : ∀ x : ℝ, DifferentiableAt ℝ g x := fun x => hg.differentiable (by simp) x
  have hgc : Continuous g := hg.continuous
  have hd : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hIcc : Ico a b ⊆ Icc a b := Ico_subset_Icc_self
  have hIoc : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  set M : ℝ := ∫ t in Ioc a b, |deriv g t| with hMdef
  set c : ℝ := (b - a)⁻¹ * ∫ y in Ico a b, g y with hcdef
  have hMint : IntegrableOn (fun t => |deriv g t|) (Ioc a b) volume := intOn _ hd.abs hIoc
  -- (1) uniform bound on increments
  have hincr : ∀ x ∈ Ico a b, ∀ y ∈ Ico a b, |g x - g y| ≤ M := by
    intro x hx y hy
    have hfd : (∫ t in y..x, deriv g t) = g x - g y :=
      integral_deriv_eq_sub' g rfl (fun t _ => hgd t) hd.continuousOn
    have huIoc : uIoc y x ⊆ Ioc a b := by
      rw [Set.uIoc_eq_union]
      rintro t (ht | ht)
      · exact ⟨lt_of_le_of_lt hy.1 ht.1, le_trans ht.2 (le_of_lt hx.2)⟩
      · exact ⟨lt_of_le_of_lt hx.1 ht.1, le_trans ht.2 (le_of_lt hy.2)⟩
    have h1 : |∫ t in y..x, deriv g t| ≤ ∫ t in uIoc y x, |deriv g t| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm_uIoc (f := deriv g) (a := y) (b := x)
    rw [← hfd]
    exact le_trans h1 (setIntegral_mono_set hMint
      (Filter.Eventually.of_forall fun t => abs_nonneg _) huIoc.eventuallyLE)
  -- (2) deviation from the average
  have hgint : IntegrableOn g (Ico a b) volume := intOn g hgc hIcc
  have hdev : ∀ x ∈ Ico a b, |g x - c| ≤ M := by
    intro x hx
    have habs : IntegrableOn (fun y => |g x - g y|) (Ico a b) volume :=
      intOn _ ((continuous_const.sub hgc).abs) hIcc
    have hconst : IntegrableOn (fun _ : ℝ => M) (Ico a b) volume :=
      intOn _ continuous_const hIcc
    have h0 : (∫ y in Ico a b, (g x - g y))
        = (b - a) * g x - ∫ y in Ico a b, g y := by
      rw [integral_sub (intOn _ continuous_const hIcc) hgint, setIntegral_const,
        volume_real_Ico (le_of_lt hab), smul_eq_mul]
    have h1 : g x - c = (b - a)⁻¹ * ∫ y in Ico a b, (g x - g y) := by
      rw [h0, hcdef]
      field_simp
      ring
    have h2 : |∫ y in Ico a b, (g x - g y)| ≤ ∫ y in Ico a b, |g x - g y| := by
      simpa [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm
          (μ := (volume : Measure ℝ).restrict (Ico a b)) (f := fun y => g x - g y)
    have h3 : (∫ y in Ico a b, |g x - g y|) ≤ ∫ y in Ico a b, M :=
      setIntegral_mono_on habs hconst measurableSet_Ico fun y hy => hincr x hx y hy
    have h4 : (∫ y in Ico a b, (M : ℝ)) = (b - a) * M := by
      rw [setIntegral_const, volume_real_Ico (le_of_lt hab), smul_eq_mul]
    have h5 : |∫ y in Ico a b, (g x - g y)| ≤ (b - a) * M :=
      le_trans h2 (by rw [← h4]; exact h3)
    rw [h1, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (b - a)⁻¹)]
    calc (b - a)⁻¹ * |∫ y in Ico a b, (g x - g y)| ≤ (b - a)⁻¹ * ((b - a) * M) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = M := by field_simp
  -- (3) Cauchy–Schwarz on the derivative
  have hCS : M ^ 2 ≤ (b - a) * ∫ t in Ioc a b, (deriv g t) ^ 2 := by
    have h := sq_integral_le (fun t => |deriv g t|) hd.abs hab
    have hsq : ∀ t : ℝ, |deriv g t| ^ 2 = (deriv g t) ^ 2 := fun t => sq_abs _
    rw [integral_congr_ae (Filter.Eventually.of_forall hsq)] at h
    exact h
  -- (4) integrate the squared deviation
  have hsqint : IntegrableOn (fun x => (g x - c) ^ 2) (Ico a b) volume :=
    intOn _ ((hgc.sub continuous_const).pow 2) hIcc
  have hMc : IntegrableOn (fun _ : ℝ => M ^ 2) (Ico a b) volume :=
    intOn _ continuous_const hIcc
  have hfin : (∫ x in Ico a b, (g x - c) ^ 2) ≤ ∫ x in Ico a b, M ^ 2 := by
    refine setIntegral_mono_on hsqint hMc measurableSet_Ico fun x hx => ?_
    have hdx := hdev x hx
    nlinarith [abs_nonneg (g x - c), sq_abs (g x - c), hdx]
  have hMc2 : (∫ x in Ico a b, (M : ℝ) ^ 2) = (b - a) * M ^ 2 := by
    rw [setIntegral_const, volume_real_Ico (le_of_lt hab), smul_eq_mul]
  have hgoal : (∫ x in Ico a b, (deriv g x) ^ 2) = ∫ t in Ioc a b, (deriv g t) ^ 2 := by
    rw [restrict_Ico_Ioc]
  rw [hgoal]
  refine le_trans hfin ?_
  rw [hMc2]
  nlinarith [hCS, hLpos.le, integral_nonneg (μ := (volume : Measure ℝ).restrict (Ioc a b))
    (f := fun t => (deriv g t) ^ 2) fun t => sq_nonneg _]

end KWCIntervalPoincare

#print axioms KWCIntervalPoincare.sq_integral_le
#print axioms KWCIntervalPoincare.interval_cell_average
