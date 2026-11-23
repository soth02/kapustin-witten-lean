import Input2RegularizedHeightTests180
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff ENNReal
namespace Input2WeakMassRegularizedBound180

/-! Helpers for fixed-`e` dominated convergence and regularized derivative absorption on `nu_h`. -/

theorem ae_height_mem_Ioo (h : ℝ) :
    ∀ᵐ x ∂(muX.restrict {x : X3 | x 2 < h}), 0 < x 2 ∧ x 2 < h := by
  have hm_pos : MeasurableSet {x : X3 | 0 < x 2} :=
    measurableSet_lt measurable_const (measurable_pi_apply (2 : Fin 3))
  have hm_lt : MeasurableSet {x : X3 | x 2 < h} :=
    measurableSet_lt (measurable_pi_apply (2 : Fin 3)) measurable_const
  have hpos : ∀ᵐ x ∂(muX.restrict {x : X3 | x 2 < h}), 0 < x 2 :=
    ae_restrict_of_ae (ae_restrict_mem hm_pos)
  have hlt : ∀ᵐ x ∂(muX.restrict {x : X3 | x 2 < h}), x 2 < h :=
    ae_restrict_mem hm_lt
  exact hpos.and hlt

theorem aestronglyMeasurable_comp_height {f : ℝ → ℝ} (hf : Measurable f) (μ : Measure X3) :
    AEStronglyMeasurable (fun x : X3 => f (x 2)) μ :=
  (hf.comp (measurable_pi_apply (2 : Fin 3))).aestronglyMeasurable

theorem aestronglyMeasurable_div_height {m : X3 → ℝ} {nu : Measure X3}
    (hm : AEStronglyMeasurable m nu) :
    AEStronglyMeasurable (fun x : X3 => m x / x 2) nu := by
  have h1 : AEStronglyMeasurable (fun x : X3 => m x * (x 2)⁻¹) nu :=
    hm.mul (aestronglyMeasurable_comp_height measurable_id.inv nu)
  exact h1.congr (Eventually.of_forall (fun x => (div_eq_mul_inv (m x) (x 2)).symm))

theorem absorbed_weight_eq {a e z y mval : ℝ} (hye : y + e ≠ 0) :
    a * ((z / (y + e)) * mval) - z * (e / (y + e) ^ 2) * mval =
      z * (((a - 1) * e + a * y) / (y + e) ^ 2) * mval := by
  have h_div : (y + e) / (y + e) ^ 2 = 1 / (y + e) := by
    rw [div_eq_iff (pow_ne_zero 2 hye)]
    calc y + e = 1 * (y + e) := (one_mul _).symm
      _ = (1 / (y + e) * (y + e)) * (y + e) := by rw [div_mul_cancel₀ 1 hye]
      _ = 1 / (y + e) * (y + e) ^ 2 := by ring
  have h_z : z / (y + e) = z * ((y + e) / (y + e) ^ 2) := by
    rw [h_div, mul_one_div]
  rw [h_z]
  ring

theorem c_coeff_nonneg {a e y : ℝ} (ha : 1 ≤ a) (he : 0 < e) (hy : 0 < y) :
    0 ≤ ((a - 1) * e + a * y) / (y + e) ^ 2 := by
  have hnum : 0 ≤ (a - 1) * e + a * y := by nlinarith
  exact div_nonneg hnum (sq_nonneg (y + e))

/-- T2 discriminator witness at `a = 1`: `c_e(y) = y / (y + e) ^ 2 > 0` for all `e > 0, y > 0`. -/
theorem c_coeff_at_one_pos {e y : ℝ} (he : 0 < e) (hy : 0 < y) :
    (((1 : ℝ) - 1) * e + (1 : ℝ) * y) / (y + e) ^ 2 = y / (y + e) ^ 2 ∧
      0 < (((1 : ℝ) - 1) * e + (1 : ℝ) * y) / (y + e) ^ 2 := by
  have heq : (((1 : ℝ) - 1) * e + (1 : ℝ) * y) / (y + e) ^ 2 = y / (y + e) ^ 2 := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hye : 0 < y + e := by linarith
  positivity

/-- Concrete value of the `a = 1` absorbed coefficient at `e = 1, y = 1`. -/
theorem c_coeff_one_one_one :
    (((1 : ℝ) - 1) * 1 + (1 : ℝ) * 1) / (1 + 1) ^ 2 = 1 / 4 := by
  norm_num

/-- Limiting mass integrand at fixed `e > 0`. -/
noncomputable def lim_f1 (zeta : ℝ → ℝ) (e : ℝ) (m : X3 → ℝ) (x : X3) : ℝ :=
  (zeta (x 2) / (x 2 + e)) * m x

/-- Limiting full derivative integrand at fixed `e > 0`. -/
noncomputable def lim_f2 (zeta : ℝ → ℝ) (e : ℝ) (q : X3 → ℝ) (x : X3) : ℝ :=
  (deriv zeta (x 2) * (x 2 / (x 2 + e)) + zeta (x 2) * (e / (x 2 + e) ^ 2)) * q x

/-- Cutoff-derivative component of the limiting derivative integrand. -/
noncomputable def lim_f2a (zeta : ℝ → ℝ) (e : ℝ) (q : X3 → ℝ) (x : X3) : ℝ :=
  deriv zeta (x 2) * (x 2 / (x 2 + e)) * q x

/-- Regularizer-derivative component of the limiting derivative integrand. -/
noncomputable def lim_f2b (zeta : ℝ → ℝ) (e : ℝ) (q : X3 → ℝ) (x : X3) : ℝ :=
  zeta (x 2) * (e / (x 2 + e) ^ 2) * q x

/-- Limiting bulk integrand at fixed `e > 0`. -/
noncomputable def lim_f3 (zeta : ℝ → ℝ) (e : ℝ) (b : X3 → ℝ) (x : X3) : ℝ :=
  zeta (x 2) * (x 2 / (x 2 + e)) * b x

theorem tendsto_integral_test_F1
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e : ℝ) (zeta : ℝ → ℝ) (m : X3 → ℝ) (phi : ℕ → ℝ → ℝ)
    (hm : Integrable m nu)
    (hphi_cont : ∀ n : ℕ, Continuous (phi n))
    (hphi_div_le : ∀ (n : ℕ) (y : ℝ), 0 < y → |phi n y / y| ≤ 1 / e)
    (hphi_div_lim : ∀ y : ℝ, 0 < y →
      Tendsto (fun n : ℕ => phi n y / y) atTop (𝓝 (zeta y / (y + e)))) :
    (∀ n : ℕ, Integrable (fun x : X3 => phi n (x 2) * (m x / x 2)) nu) ∧
      Tendsto (fun n : ℕ => ∫ x : X3, phi n (x 2) * (m x / x 2) ∂nu)
        atTop (𝓝 (∫ x : X3, lim_f1 zeta e m x ∂nu)) := by
  have hF1_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x : X3 => phi n (x 2) * (m x / x 2)) nu :=
    fun n =>
      (aestronglyMeasurable_comp_height (hphi_cont n).measurable nu).mul
        (aestronglyMeasurable_div_height hm.aestronglyMeasurable)
  have hF1_dom : ∀ n : ℕ, ∀ᵐ x ∂nu, ‖phi n (x 2) * (m x / x 2)‖ ≤ (1 / e) * ‖m x‖ := by
    intro n
    filter_upwards [hpos] with x hy
    have hrew : phi n (x 2) * (m x / x 2) = (phi n (x 2) / x 2) * m x := by ring
    rw [hrew, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hphi_div_le n (x 2) hy) (abs_nonneg _)
  have hF1_lim : ∀ᵐ x ∂nu,
      Tendsto (fun n : ℕ => phi n (x 2) * (m x / x 2)) atTop (𝓝 (lim_f1 zeta e m x)) := by
    filter_upwards [hpos] with x hy
    have h1 := (hphi_div_lim (x 2) hy).mul_const (m x)
    refine h1.congr (fun n => ?_)
    ring
  refine ⟨fun n => (hm.norm.const_mul (1 / e)).mono' (hF1_meas n) (hF1_dom n), ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun x : X3 => (1 / e) * ‖m x‖)
    hF1_meas (hm.norm.const_mul (1 / e)) hF1_dom hF1_lim

theorem tendsto_integral_test_F2
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e C : ℝ) (zeta : ℝ → ℝ) (q : X3 → ℝ) (phi : ℕ → ℝ → ℝ)
    (hq : Integrable q nu)
    (hphi_deriv_le : ∀ (n : ℕ) (y : ℝ), 0 < y → |deriv (phi n) y| ≤ C)
    (hphi_deriv_lim : ∀ y : ℝ, 0 < y →
      Tendsto (fun n : ℕ => deriv (phi n) y) atTop
        (𝓝 (deriv zeta y * (y / (y + e)) + zeta y * (e / (y + e) ^ 2)))) :
    (∀ n : ℕ, Integrable (fun x : X3 => deriv (phi n) (x 2) * q x) nu) ∧
      Tendsto (fun n : ℕ => ∫ x : X3, deriv (phi n) (x 2) * q x ∂nu)
        atTop (𝓝 (∫ x : X3, lim_f2 zeta e q x ∂nu)) := by
  have hF2_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x : X3 => deriv (phi n) (x 2) * q x) nu :=
    fun n =>
      (aestronglyMeasurable_comp_height (measurable_deriv (phi n)) nu).mul hq.aestronglyMeasurable
  have hF2_dom : ∀ n : ℕ, ∀ᵐ x ∂nu, ‖deriv (phi n) (x 2) * q x‖ ≤ C * ‖q x‖ := by
    intro n
    filter_upwards [hpos] with x hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hphi_deriv_le n (x 2) hy) (abs_nonneg _)
  have hF2_lim : ∀ᵐ x ∂nu,
      Tendsto (fun n : ℕ => deriv (phi n) (x 2) * q x) atTop (𝓝 (lim_f2 zeta e q x)) := by
    filter_upwards [hpos] with x hy
    exact (hphi_deriv_lim (x 2) hy).mul_const (q x)
  refine ⟨fun n => (hq.norm.const_mul C).mono' (hF2_meas n) (hF2_dom n), ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun x : X3 => C * ‖q x‖)
    hF2_meas (hq.norm.const_mul C) hF2_dom hF2_lim

theorem tendsto_integral_test_F3
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e : ℝ) (zeta : ℝ → ℝ) (b : X3 → ℝ) (phi : ℕ → ℝ → ℝ)
    (hb : Integrable b nu)
    (hphi_cont : ∀ n : ℕ, Continuous (phi n))
    (hphi_unit : ∀ (n : ℕ) (y : ℝ), 0 ≤ phi n y ∧ phi n y ≤ 1)
    (hphi_div_lim : ∀ y : ℝ, 0 < y →
      Tendsto (fun n : ℕ => phi n y / y) atTop (𝓝 (zeta y / (y + e)))) :
    (∀ n : ℕ, Integrable (fun x : X3 => phi n (x 2) * b x) nu) ∧
      Tendsto (fun n : ℕ => ∫ x : X3, phi n (x 2) * b x ∂nu)
        atTop (𝓝 (∫ x : X3, lim_f3 zeta e b x ∂nu)) := by
  have hF3_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x : X3 => phi n (x 2) * b x) nu :=
    fun n =>
      (aestronglyMeasurable_comp_height (hphi_cont n).measurable nu).mul hb.aestronglyMeasurable
  have hF3_dom : ∀ n : ℕ, ∀ᵐ x ∂nu, ‖phi n (x 2) * b x‖ ≤ ‖b x‖ := by
    intro n
    filter_upwards [hpos] with x _
    obtain ⟨hp0, hp1⟩ := hphi_unit n (x 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp0, Real.norm_eq_abs]
    calc phi n (x 2) * |b x| ≤ 1 * |b x| := mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
      _ = |b x| := one_mul _
  have hF3_lim : ∀ᵐ x ∂nu,
      Tendsto (fun n : ℕ => phi n (x 2) * b x) atTop (𝓝 (lim_f3 zeta e b x)) := by
    filter_upwards [hpos] with x hy
    have hy0 : x 2 ≠ 0 := hy.ne'
    have h1 := ((hphi_div_lim (x 2) hy).mul_const (x 2)).mul_const (b x)
    have hgoal : (zeta (x 2) / (x 2 + e)) * x 2 * b x = lim_f3 zeta e b x := by
      dsimp only [lim_f3]
      ring
    rw [← hgoal]
    refine h1.congr (fun n => ?_)
    rw [div_mul_cancel₀ _ hy0]
  refine ⟨fun n => hb.norm.mono' (hF3_meas n) (hF3_dom n), ?_⟩
  exact tendsto_integral_of_dominated_convergence (fun x : X3 => ‖b x‖)
    hF3_meas hb.norm hF3_dom hF3_lim

theorem integrable_lim_f1
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e : ℝ) (he : 0 < e) (zeta : ℝ → ℝ) (m : X3 → ℝ)
    (hm : Integrable m nu)
    (hzeta_cont : Continuous zeta)
    (hzeta_bounds : ∀ y : ℝ, 0 ≤ zeta y ∧ zeta y ≤ 1) :
    Integrable (lim_f1 zeta e m) nu := by
  have hf1_meas : AEStronglyMeasurable (lim_f1 zeta e m) nu :=
    (aestronglyMeasurable_comp_height
      (hzeta_cont.measurable.div (measurable_id.add measurable_const)) nu).mul
      hm.aestronglyMeasurable
  refine (hm.norm.const_mul (1 / e)).mono' hf1_meas ?_
  filter_upwards [hpos] with x hy
  dsimp only [lim_f1]
  have hye : 0 < x 2 + e := by linarith
  obtain ⟨hz0, hz1⟩ := hzeta_bounds (x 2)
  have hnonneg : 0 ≤ zeta (x 2) / (x 2 + e) := div_nonneg hz0 hye.le
  have hle : zeta (x 2) / (x 2 + e) ≤ 1 / e := by
    calc zeta (x 2) / (x 2 + e) = zeta (x 2) * (1 / (x 2 + e)) := div_eq_mul_one_div _ _
      _ ≤ 1 * (1 / e) :=
        mul_le_mul hz1 (Input2RegularizedHeightTests180.one_div_add_le_one_div hy he)
          (one_div_pos.mpr hye).le zero_le_one
      _ = 1 / e := one_mul _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

theorem integrable_lim_f2a
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e L : ℝ) (he : 0 < e) (hL0 : 0 ≤ L) (zeta : ℝ → ℝ) (q : X3 → ℝ)
    (hq : Integrable q nu)
    (hzeta_deriv : ∀ y : ℝ, |deriv zeta y| ≤ L) :
    Integrable (lim_f2a zeta e q) nu := by
  have hf2a_meas : AEStronglyMeasurable (lim_f2a zeta e q) nu :=
    (aestronglyMeasurable_comp_height
      ((measurable_deriv zeta).mul (measurable_id.div (measurable_id.add measurable_const))) nu).mul
      hq.aestronglyMeasurable
  refine (hq.norm.const_mul L).mono' hf2a_meas ?_
  filter_upwards [hpos] with x hy
  dsimp only [lim_f2a]
  have hye : 0 < x 2 + e := by linarith
  have hr0 : 0 ≤ x 2 / (x 2 + e) := div_nonneg hy.le hye.le
  have hr1 : x 2 / (x 2 + e) ≤ 1 := (div_le_one hye).mpr (by linarith)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr0, Real.norm_eq_abs]
  have h1 : |deriv zeta (x 2)| * (x 2 / (x 2 + e)) ≤ L * 1 :=
    mul_le_mul (hzeta_deriv (x 2)) hr1 hr0 hL0
  rw [mul_one] at h1
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

theorem integrable_lim_f2b
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e : ℝ) (he : 0 < e) (zeta : ℝ → ℝ) (q : X3 → ℝ)
    (hq : Integrable q nu)
    (hzeta_cont : Continuous zeta)
    (hzeta_bounds : ∀ y : ℝ, 0 ≤ zeta y ∧ zeta y ≤ 1) :
    Integrable (lim_f2b zeta e q) nu := by
  have hf2b_meas : AEStronglyMeasurable (lim_f2b zeta e q) nu :=
    (aestronglyMeasurable_comp_height
      (hzeta_cont.measurable.mul
        (measurable_const.div ((measurable_id.add measurable_const).pow_const 2))) nu).mul
      hq.aestronglyMeasurable
  refine (hq.norm.const_mul (1 / e)).mono' hf2b_meas ?_
  filter_upwards [hpos] with x hy
  dsimp only [lim_f2b]
  obtain ⟨hz0, hz1⟩ := hzeta_bounds (x 2)
  have hdr0 : 0 ≤ e / (x 2 + e) ^ 2 := by positivity
  have hdr1 : e / (x 2 + e) ^ 2 ≤ 1 / e :=
    Input2RegularizedHeightTests180.div_sq_add_le_one_div hy he
  have hnonneg : 0 ≤ zeta (x 2) * (e / (x 2 + e) ^ 2) := mul_nonneg hz0 hdr0
  have hle : zeta (x 2) * (e / (x 2 + e) ^ 2) ≤ 1 / e := by
    calc zeta (x 2) * (e / (x 2 + e) ^ 2) ≤ 1 * (1 / e) :=
        mul_le_mul hz1 hdr1 hdr0 zero_le_one
      _ = 1 / e := one_mul _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

theorem integrable_lim_f3
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e : ℝ) (he : 0 < e) (zeta : ℝ → ℝ) (b : X3 → ℝ)
    (hb : Integrable b nu)
    (hzeta_cont : Continuous zeta)
    (hzeta_bounds : ∀ y : ℝ, 0 ≤ zeta y ∧ zeta y ≤ 1) :
    Integrable (lim_f3 zeta e b) nu := by
  have hf3_meas : AEStronglyMeasurable (lim_f3 zeta e b) nu :=
    (aestronglyMeasurable_comp_height
      (hzeta_cont.measurable.mul
        (measurable_id.div (measurable_id.add measurable_const))) nu).mul
      hb.aestronglyMeasurable
  refine hb.norm.mono' hf3_meas ?_
  filter_upwards [hpos] with x hy
  dsimp only [lim_f3]
  have hye : 0 < x 2 + e := by linarith
  obtain ⟨hz0, hz1⟩ := hzeta_bounds (x 2)
  have hr0 : 0 ≤ x 2 / (x 2 + e) := div_nonneg hy.le hye.le
  have hr1 : x 2 / (x 2 + e) ≤ 1 := (div_le_one hye).mpr (by linarith)
  have hnonneg : 0 ≤ zeta (x 2) * (x 2 / (x 2 + e)) := mul_nonneg hz0 hr0
  have hle : zeta (x 2) * (x 2 / (x 2 + e)) ≤ 1 := by
    calc zeta (x 2) * (x 2 / (x 2 + e)) ≤ 1 * 1 := mul_le_mul hz1 hr1 hr0 zero_le_one
      _ = 1 := one_mul _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg, Real.norm_eq_abs]
  calc zeta (x 2) * (x 2 / (x 2 + e)) * |b x| ≤ 1 * |b x| :=
      mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = |b x| := one_mul _

theorem integral_lim_f2_bound
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e L : ℝ) (he : 0 < e) (hL0 : 0 ≤ L) (zeta : ℝ → ℝ) (m q : X3 → ℝ)
    (hm : Integrable m nu)
    (hq : Integrable q nu)
    (hqm : ∀ᵐ x ∂nu, |q x| ≤ m x)
    (hzeta_cont : Continuous zeta)
    (hzeta_bounds : ∀ y : ℝ, 0 ≤ zeta y ∧ zeta y ≤ 1)
    (hzeta_deriv : ∀ y : ℝ, |deriv zeta y| ≤ L) :
    -(∫ x : X3, lim_f2 zeta e q x ∂nu) ≤
      L * (∫ x : X3, m x ∂nu) + (∫ x : X3, lim_f2b zeta e m x ∂nu) := by
  have hf2a_int : Integrable (lim_f2a zeta e q) nu :=
    integrable_lim_f2a nu hpos e L he hL0 zeta q hq hzeta_deriv
  have hf2b_int : Integrable (lim_f2b zeta e q) nu :=
    integrable_lim_f2b nu hpos e he zeta q hq hzeta_cont hzeta_bounds
  have hf2b_m_int : Integrable (lim_f2b zeta e m) nu :=
    integrable_lim_f2b nu hpos e he zeta m hm hzeta_cont hzeta_bounds
  have hf2_split :
      (∫ x : X3, lim_f2 zeta e q x ∂nu) =
        (∫ x : X3, lim_f2a zeta e q x ∂nu) + (∫ x : X3, lim_f2b zeta e q x ∂nu) := by
    have heq : lim_f2 zeta e q = fun x : X3 => lim_f2a zeta e q x + lim_f2b zeta e q x := by
      ext x
      dsimp only [lim_f2, lim_f2a, lim_f2b]
      ring
    rw [heq, integral_add hf2a_int hf2b_int]
  have h_bound_2a : -(∫ x : X3, lim_f2a zeta e q x ∂nu) ≤ L * (∫ x : X3, m x ∂nu) := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono_ae hf2a_int.neg (hm.const_mul L) ?_
    filter_upwards [hpos, hqm] with x hy hqmx
    dsimp only [lim_f2a]
    have hye : 0 < x 2 + e := by linarith
    have hr0 : 0 ≤ x 2 / (x 2 + e) := div_nonneg hy.le hye.le
    have hr1 : x 2 / (x 2 + e) ≤ 1 := (div_le_one hye).mpr (by linarith)
    have h1 : |deriv zeta (x 2)| * (x 2 / (x 2 + e)) ≤ L := by
      calc |deriv zeta (x 2)| * (x 2 / (x 2 + e)) ≤ L * 1 :=
          mul_le_mul (hzeta_deriv (x 2)) hr1 hr0 hL0
        _ = L := mul_one _
    calc -(deriv zeta (x 2) * (x 2 / (x 2 + e)) * q x)
        ≤ |deriv zeta (x 2) * (x 2 / (x 2 + e)) * q x| := neg_le_abs _
      _ = (|deriv zeta (x 2)| * (x 2 / (x 2 + e))) * |q x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr0]
      _ ≤ L * m x := mul_le_mul h1 hqmx (abs_nonneg _) hL0
  have h_bound_2b : -(∫ x : X3, lim_f2b zeta e q x ∂nu) ≤ (∫ x : X3, lim_f2b zeta e m x ∂nu) := by
    rw [← integral_neg]
    refine integral_mono_ae hf2b_int.neg hf2b_m_int ?_
    filter_upwards [hpos, hqm] with x _ hqmx
    dsimp only [lim_f2b]
    obtain ⟨hz0, _⟩ := hzeta_bounds (x 2)
    have hdr0 : 0 ≤ e / (x 2 + e) ^ 2 := by positivity
    have hw0 : 0 ≤ zeta (x 2) * (e / (x 2 + e) ^ 2) := mul_nonneg hz0 hdr0
    have hq_le : -q x ≤ m x := (neg_le_abs (q x)).trans hqmx
    calc -(zeta (x 2) * (e / (x 2 + e) ^ 2) * q x)
        = zeta (x 2) * (e / (x 2 + e) ^ 2) * (-q x) := by ring
      _ ≤ zeta (x 2) * (e / (x 2 + e) ^ 2) * m x := mul_le_mul_of_nonneg_left hq_le hw0
  rw [hf2_split]
  linarith

theorem integral_lim_f3_bound
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (e : ℝ) (he : 0 < e) (zeta : ℝ → ℝ) (b : X3 → ℝ)
    (hb : Integrable b nu)
    (hb0 : ∀ᵐ x ∂nu, 0 ≤ b x)
    (hzeta_cont : Continuous zeta)
    (hzeta_bounds : ∀ y : ℝ, 0 ≤ zeta y ∧ zeta y ≤ 1) :
    (∫ x : X3, lim_f3 zeta e b x ∂nu) ≤ (∫ x : X3, b x ∂nu) := by
  have hf3_int : Integrable (lim_f3 zeta e b) nu :=
    integrable_lim_f3 nu hpos e he zeta b hb hzeta_cont hzeta_bounds
  refine integral_mono_ae hf3_int hb ?_
  filter_upwards [hpos, hb0] with x hy hbx
  dsimp only [lim_f3]
  have hye : 0 < x 2 + e := by linarith
  obtain ⟨hz0, hz1⟩ := hzeta_bounds (x 2)
  have hr0 : 0 ≤ x 2 / (x 2 + e) := div_nonneg hy.le hye.le
  have hr1 : x 2 / (x 2 + e) ≤ 1 := (div_le_one hye).mpr (by linarith)
  have hle : zeta (x 2) * (x 2 / (x 2 + e)) ≤ 1 := by
    calc zeta (x 2) * (x 2 / (x 2 + e)) ≤ 1 * 1 := mul_le_mul hz1 hr1 hr0 zero_le_one
      _ = 1 := one_mul _
  calc zeta (x 2) * (x 2 / (x 2 + e)) * b x ≤ 1 * b x :=
      mul_le_mul_of_nonneg_right hle hbx
    _ = b x := one_mul _

theorem absorbed_g_properties
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (a e : ℝ) (ha : 1 ≤ a) (he : 0 < e) (zeta : ℝ → ℝ) (m : X3 → ℝ)
    (hm : Integrable m nu)
    (hm0 : ∀ᵐ x ∂nu, 0 ≤ m x)
    (hzeta_cont : Continuous zeta)
    (hzeta_bounds : ∀ y : ℝ, 0 ≤ zeta y ∧ zeta y ≤ 1) :
    let g : X3 → ℝ := fun x =>
      zeta (x 2) * (((a - 1) * e + a * x 2) / (x 2 + e) ^ 2) * m x
    Integrable g nu ∧
      (∀ᵐ x ∂nu, 0 ≤ g x) ∧
      (∫ x : X3, g x ∂nu) =
        a * (∫ x : X3, lim_f1 zeta e m x ∂nu) - (∫ x : X3, lim_f2b zeta e m x ∂nu) := by
  intro g
  have hf1_int : Integrable (lim_f1 zeta e m) nu :=
    integrable_lim_f1 nu hpos e he zeta m hm hzeta_cont hzeta_bounds
  have hf2b_m_int : Integrable (lim_f2b zeta e m) nu :=
    integrable_lim_f2b nu hpos e he zeta m hm hzeta_cont hzeta_bounds
  have hg_ae_eq : (fun x : X3 => a * lim_f1 zeta e m x - lim_f2b zeta e m x) =ᵐ[nu] g := by
    filter_upwards [hpos] with x hy
    dsimp only [lim_f1, lim_f2b, g]
    have hye : x 2 + e ≠ 0 := by linarith
    exact absorbed_weight_eq hye
  have hg_int : Integrable g nu :=
    ((hf1_int.const_mul a).sub hf2b_m_int).congr hg_ae_eq
  have hg_nonneg : ∀ᵐ x ∂nu, 0 ≤ g x := by
    filter_upwards [hpos, hm0] with x hy hmx
    dsimp only [g]
    obtain ⟨hz0, _⟩ := hzeta_bounds (x 2)
    have hc0 : 0 ≤ ((a - 1) * e + a * x 2) / (x 2 + e) ^ 2 := c_coeff_nonneg ha he hy
    exact mul_nonneg (mul_nonneg hz0 hc0) hmx
  have hg_int_eq :
      (∫ x : X3, g x ∂nu) =
        a * (∫ x : X3, lim_f1 zeta e m x ∂nu) - (∫ x : X3, lim_f2b zeta e m x ∂nu) := by
    rw [integral_congr_ae hg_ae_eq.symm, integral_sub (hf1_int.const_mul a) hf2b_m_int,
      integral_const_mul]
  exact ⟨hg_int, hg_nonneg, hg_int_eq⟩

theorem regularized_mass_bound
  (h a : ℝ) (hh : 0 < h) (ha : 1 ≤ a)
  (m q b : X3 → ℝ) :
  let nu : Measure X3 := muX.restrict {x : X3 | x 2 < h}
  let zeta : ℝ → ℝ := fun y => 1 - Real.smoothTransition (3 * y / h - 1)
  Integrable m nu →
  Integrable q nu →
  Integrable b nu →
  (∀ᵐ x ∂nu, 0 ≤ m x) →
  (∀ᵐ x ∂nu, 0 ≤ b x) →
  (∀ᵐ x ∂nu, |q x| ≤ m x) →
  (∀ phi : ℝ → ℝ,
    ContDiff ℝ ∞ phi → HasCompactSupport phi →
    tsupport phi ⊆ Ioo 0 h → (∀ y : ℝ, 0 ≤ phi y) →
      a * (∫ x : X3, phi (x 2) * (m x / x 2) ∂nu) ≤
        -(∫ x : X3, deriv phi (x 2) * q x ∂nu) +
          (∫ x : X3, phi (x 2) * b x ∂nu)) →
  ∃ L : ℝ, 0 ≤ L ∧
    ∀ e : ℝ, 0 < e →
      let g : X3 → ℝ := fun x =>
        zeta (x 2) * (((a - 1) * e + a * x 2) / (x 2 + e) ^ 2) * m x
      Integrable g nu ∧
        (∀ᵐ x ∂nu, 0 ≤ g x) ∧
        (∫ x : X3, g x ∂nu) ≤
          L * (∫ x : X3, m x ∂nu) + (∫ x : X3, b x ∂nu) := by
  intro nu zeta hm hq hb hm0 hb0 hqm hweak
  obtain ⟨L, hL0, hzeta_cd, hzeta_bounds, -, -, hzeta_deriv, hfam⟩ :=
    Input2RegularizedHeightTests180.regularized_height_tests h hh
  have hpos : ∀ᵐ x ∂nu, 0 < x 2 := (ae_height_mem_Ioo h).mono (fun _ hx => hx.1)
  refine ⟨L, hL0, fun e he => ?_⟩
  intro g
  obtain ⟨C, -, phi, hphi_adm, hphi_bounds, hphi_div_lim, hphi_deriv_lim⟩ := hfam e he
  obtain ⟨hF1_int, hT1⟩ :=
    tendsto_integral_test_F1 nu hpos e zeta m phi hm
      (fun n => (hphi_adm n).1.continuous)
      (fun n y hy => (hphi_bounds n y hy).1)
      hphi_div_lim
  obtain ⟨hF2_int, hT2⟩ :=
    tendsto_integral_test_F2 nu hpos e C zeta q phi hq
      (fun n y hy => (hphi_bounds n y hy).2)
      hphi_deriv_lim
  obtain ⟨hF3_int, hT3⟩ :=
    tendsto_integral_test_F3 nu hpos e zeta b phi hb
      (fun n => (hphi_adm n).1.continuous)
      (fun n y => (hphi_adm n).2.2.2 y)
      hphi_div_lim
  have h_ineq_n : ∀ n : ℕ,
      a * (∫ x : X3, phi n (x 2) * (m x / x 2) ∂nu) ≤
        -(∫ x : X3, deriv (phi n) (x 2) * q x ∂nu) +
          (∫ x : X3, phi n (x 2) * b x ∂nu) := by
    intro n
    have _ := hF1_int n
    have _ := hF2_int n
    have _ := hF3_int n
    exact hweak (phi n) (hphi_adm n).1 (hphi_adm n).2.1 (hphi_adm n).2.2.1
      (fun y => ((hphi_adm n).2.2.2 y).1)
  have h_lim_ineq :
      a * (∫ x : X3, lim_f1 zeta e m x ∂nu) ≤
        -(∫ x : X3, lim_f2 zeta e q x ∂nu) + (∫ x : X3, lim_f3 zeta e b x ∂nu) :=
    le_of_tendsto_of_tendsto (hT1.const_mul a) (hT2.neg.add hT3) (Eventually.of_forall h_ineq_n)
  have h_bound_2 :
      -(∫ x : X3, lim_f2 zeta e q x ∂nu) ≤
        L * (∫ x : X3, m x ∂nu) + (∫ x : X3, lim_f2b zeta e m x ∂nu) :=
    integral_lim_f2_bound nu hpos e L he hL0 zeta m q hm hq hqm
      hzeta_cd.continuous hzeta_bounds hzeta_deriv
  have h_bound_3 :
      (∫ x : X3, lim_f3 zeta e b x ∂nu) ≤ (∫ x : X3, b x ∂nu) :=
    integral_lim_f3_bound nu hpos e he zeta b hb hb0 hzeta_cd.continuous hzeta_bounds
  obtain ⟨hg_int, hg_nonneg, hg_int_eq⟩ :=
    absorbed_g_properties nu hpos a e ha he zeta m hm hm0 hzeta_cd.continuous hzeta_bounds
  refine ⟨hg_int, hg_nonneg, ?_⟩
  linarith

end Input2WeakMassRegularizedBound180
