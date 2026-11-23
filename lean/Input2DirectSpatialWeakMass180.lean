import Input2WeakMassRegularizedBound180
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff ENNReal
namespace Input2DirectSpatialWeakMass180

/-- Regularization parameter sequence `e_n = 1 / (n + 1) > 0` tending to `0`. -/
noncomputable def e_seq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem e_seq_pos (n : ℕ) : 0 < e_seq n := by
  unfold e_seq
  positivity

theorem e_seq_tendsto_zero : Tendsto e_seq atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Regularized collar-cutoff mass integrand at parameter `e`. -/
noncomputable def reg_g (h a : ℝ) (m : X3 → ℝ) (e : ℝ) (x : X3) : ℝ :=
  Input2RegularizedHeightTests180.zeta_cutoff h (x 2) *
    (((a - 1) * e + a * x 2) / (x 2 + e) ^ 2) * m x

/-- Scaled collar-cutoff inverse-height mass integrand `zeta(x_3) * (a / x_3) * m(x)`. -/
noncomputable def cutoff_mass_a (h a : ℝ) (m : X3 → ℝ) (x : X3) : ℝ :=
  Input2RegularizedHeightTests180.zeta_cutoff h (x 2) * (a / x 2) * m x

/-- Unscaled collar-cutoff inverse-height mass integrand `zeta(x_3) * (m(x) / x_3)`. -/
noncomputable def cutoff_mass (h : ℝ) (m : X3 → ℝ) (x : X3) : ℝ :=
  Input2RegularizedHeightTests180.zeta_cutoff h (x 2) * (m x / x 2)

/-- Bochner-to-Lebesgue bridge: if `0 ≤ᵐ[nu] g`, `Integrable g nu`, and `∫ g ≤ M`,
then `∫⁻ x, ENNReal.ofReal (g x) ∂nu ≤ ENNReal.ofReal M`. -/
theorem lintegral_ofReal_le_of_integrable
    (nu : Measure X3) {g : X3 → ℝ} {M : ℝ}
    (hg_int : Integrable g nu)
    (hg_nn : ∀ᵐ x ∂nu, 0 ≤ g x)
    (hg_le : (∫ x : X3, g x ∂nu) ≤ M) :
    (∫⁻ x : X3, ENNReal.ofReal (g x) ∂nu) ≤ ENNReal.ofReal M := by
  have h_nn' : (0 : X3 → ℝ) ≤ᵐ[nu] g := hg_nn
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int h_nn']
  exact ENNReal.ofReal_le_ofReal hg_le

/-- First discriminator: uniform Lebesgue integral bound along `e_seq n` from the
regularized weak-test bound. -/
theorem uniform_lintegral_bound_of_weak_tests
    (h a : ℝ) (hh : 0 < h) (ha : 1 ≤ a)
    (m q b : X3 → ℝ) :
    let nu : Measure X3 := muX.restrict {x : X3 | x 2 < h}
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
    ∃ M : ℝ, ∀ n : ℕ,
      Integrable (reg_g h a m (e_seq n)) nu ∧
      (∀ᵐ x ∂nu, 0 ≤ reg_g h a m (e_seq n) x) ∧
      (∫⁻ x : X3, ENNReal.ofReal (reg_g h a m (e_seq n) x) ∂nu) ≤ ENNReal.ofReal M := by
  intro nu hm hq hb hm0 hb0 hqm hweak
  obtain ⟨L, _, hL⟩ :=
    Input2WeakMassRegularizedBound180.regularized_mass_bound
      h a hh ha m q b hm hq hb hm0 hb0 hqm hweak
  refine ⟨L * (∫ x : X3, m x ∂nu) + (∫ x : X3, b x ∂nu), fun n => ?_⟩
  obtain ⟨hg_int, hg_nn, hg_le⟩ := hL (e_seq n) (e_seq_pos n)
  exact ⟨hg_int, hg_nn, lintegral_ofReal_le_of_integrable nu hg_int hg_nn hg_le⟩

/-- For `0 < y`, the regularized multiplier `((a - 1) * e_n + a * y) / (y + e_n)^2`
converges to `a / y` as `n → ∞`. -/
theorem c_seq_tendsto (a : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => ((a - 1) * e_seq n + a * y) / (y + e_seq n) ^ 2)
      atTop (𝓝 (a / y)) := by
  have h_num : Tendsto (fun n : ℕ => (a - 1) * e_seq n + a * y) atTop (𝓝 ((a - 1) * 0 + a * y)) :=
    (tendsto_const_nhds.mul e_seq_tendsto_zero).add tendsto_const_nhds
  have h_den : Tendsto (fun n : ℕ => (y + e_seq n) ^ 2) atTop (𝓝 ((y + 0) ^ 2)) :=
    (tendsto_const_nhds.add e_seq_tendsto_zero).pow 2
  have h_den_ne : (y + 0) ^ 2 ≠ 0 := by positivity
  have h_div := h_num.div h_den h_den_ne
  have h_eq : ((a - 1) * 0 + a * y) / (y + 0) ^ 2 = a / y := by
    have hy_ne : y ≠ 0 := ne_of_gt hy
    field_simp [hy_ne]
    ring
  rwa [h_eq] at h_div

/-- Pointwise convergence of `reg_g` along `e_seq` when `0 < x 2`. -/
theorem reg_g_tendsto (h a : ℝ) (m : X3 → ℝ) {x : X3} (hx : 0 < x 2) :
    Tendsto (fun n : ℕ => reg_g h a m (e_seq n) x) atTop (𝓝 (cutoff_mass_a h a m x)) := by
  unfold reg_g cutoff_mass_a
  exact (tendsto_const_nhds.mul (c_seq_tendsto a hx)).mul tendsto_const_nhds

/-- Almost everywhere on `nu`, `ENNReal.ofReal (cutoff_mass_a h a m x)` equals the `liminf`
of `ENNReal.ofReal (reg_g h a m (e_seq n) x)`. -/
theorem ofReal_reg_g_liminf_ae
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2) (h a : ℝ) (m : X3 → ℝ) :
    (fun x : X3 => ENNReal.ofReal (cutoff_mass_a h a m x)) =ᵐ[nu]
      (fun x : X3 => liminf (fun n : ℕ => ENNReal.ofReal (reg_g h a m (e_seq n) x)) atTop) := by
  filter_upwards [hpos] with x hx
  exact (Filter.Tendsto.liminf_eq (ENNReal.tendsto_ofReal (reg_g_tendsto h a m hx))).symm

/-- Upper bound on `liminf` of an `ℝ≥0∞`-valued sequence from a uniform upper bound. -/
theorem liminf_le_of_forall_le {u : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (h : ∀ n : ℕ, u n ≤ B) :
    liminf u atTop ≤ B := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  exact iSup_le fun n => (iInf₂_le n le_rfl).trans (h n)

/-- Fatou passage: from a uniform `lintegral` bound on `reg_g h a m (e_seq n)`,
deduce `Integrable (cutoff_mass_a h a m) nu`. -/
theorem integrable_cutoff_mass_a
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    (h a : ℝ) (ha : 1 ≤ a) (m : X3 → ℝ)
    (hm : Integrable m nu) (hm0 : ∀ᵐ x ∂nu, 0 ≤ m x)
    {M : ℝ}
    (hg_int : ∀ n : ℕ, Integrable (reg_g h a m (e_seq n)) nu)
    (hg_bound : ∀ n : ℕ,
      (∫⁻ x : X3, ENNReal.ofReal (reg_g h a m (e_seq n) x) ∂nu) ≤ ENNReal.ofReal M) :
    Integrable (cutoff_mass_a h a m) nu := by
  have h_zeta_meas :
      AEStronglyMeasurable (fun x : X3 => Input2RegularizedHeightTests180.zeta_cutoff h (x 2)) nu :=
    Input2WeakMassRegularizedBound180.aestronglyMeasurable_comp_height
      (Input2RegularizedHeightTests180.zeta_contDiff h).continuous.measurable nu
  have h_adiv_meas : AEStronglyMeasurable (fun x : X3 => a / x 2) nu :=
    Input2WeakMassRegularizedBound180.aestronglyMeasurable_div_height aestronglyMeasurable_const
  have h_meas : AEStronglyMeasurable (cutoff_mass_a h a m) nu :=
    (h_zeta_meas.mul h_adiv_meas).mul hm.aestronglyMeasurable
  have h_nn : (0 : X3 → ℝ) ≤ᵐ[nu] cutoff_mass_a h a m := by
    filter_upwards [hpos, hm0] with x hx hm_x
    unfold cutoff_mass_a
    have h_zeta_nn : 0 ≤ Input2RegularizedHeightTests180.zeta_cutoff h (x 2) :=
      (Input2RegularizedHeightTests180.zeta_bounds h (x 2)).1
    have ha_nn : 0 ≤ a := by linarith
    have h_adiv_nn : 0 ≤ a / x 2 := div_nonneg ha_nn (le_of_lt hx)
    exact mul_nonneg (mul_nonneg h_zeta_nn h_adiv_nn) hm_x
  have h_lint_le : (∫⁻ x : X3, ENNReal.ofReal (cutoff_mass_a h a m x) ∂nu) ≤ ENNReal.ofReal M :=
    calc
      (∫⁻ x : X3, ENNReal.ofReal (cutoff_mass_a h a m x) ∂nu)
        = ∫⁻ x : X3, liminf (fun n : ℕ => ENNReal.ofReal (reg_g h a m (e_seq n) x)) atTop ∂nu :=
          lintegral_congr_ae (ofReal_reg_g_liminf_ae nu hpos h a m)
      _ ≤ liminf (fun n : ℕ => ∫⁻ x : X3, ENNReal.ofReal (reg_g h a m (e_seq n) x) ∂nu) atTop :=
          MeasureTheory.lintegral_liminf_le'
            (fun n => (hg_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal M := liminf_le_of_forall_le hg_bound
  have h_fin : HasFiniteIntegral (cutoff_mass_a h a m) nu :=
    (MeasureTheory.hasFiniteIntegral_iff_ofReal h_nn).2
      (lt_of_le_of_lt h_lint_le ENNReal.ofReal_lt_top)
  exact ⟨h_meas, h_fin⟩

/-- Unscaling by `a⁻¹` when `1 ≤ a`: from `Integrable (cutoff_mass_a h a m) nu`,
deduce `Integrable (cutoff_mass h m) nu`. -/
theorem integrable_cutoff_mass
    (nu : Measure X3) (h a : ℝ) (ha : 1 ≤ a) (m : X3 → ℝ)
    (hcut_a : Integrable (cutoff_mass_a h a m) nu) :
    Integrable (cutoff_mass h m) nu := by
  have ha_ne : a ≠ 0 := by linarith
  have h_eq : cutoff_mass h m = fun x : X3 => a⁻¹ * cutoff_mass_a h a m x := by
    funext x
    unfold cutoff_mass cutoff_mass_a
    calc
      Input2RegularizedHeightTests180.zeta_cutoff h (x 2) * (m x / x 2)
        = (a⁻¹ * a) * (Input2RegularizedHeightTests180.zeta_cutoff h (x 2) * (m x / x 2)) := by
          rw [inv_mul_cancel₀ ha_ne, one_mul]
      _ = a⁻¹ * (Input2RegularizedHeightTests180.zeta_cutoff h (x 2) * (a / x 2) * m x) := by
          ring
  rw [h_eq]
  exact hcut_a.const_mul a⁻¹

/-- Second discriminator (collar split majorant): for `0 < h`, `0 < y`, and `0 ≤ m_val`,
`m_val / y ≤ zeta_cutoff h y * (m_val / y) + (3 / h) * m_val`. -/
theorem collar_majorant_bound {h y m_val : ℝ} (hh : 0 < h) (hy : 0 < y) (hm : 0 ≤ m_val) :
    m_val / y ≤
      Input2RegularizedHeightTests180.zeta_cutoff h y * (m_val / y) + (3 / h) * m_val := by
  by_cases hy3 : y ≤ h / 3
  · rw [Input2RegularizedHeightTests180.zeta_eq_one_of_le hh hy3, one_mul]
    have h_nonneg : 0 ≤ (3 / h) * m_val := by positivity
    linarith
  · push_neg at hy3
    have h_zeta_nn : 0 ≤ Input2RegularizedHeightTests180.zeta_cutoff h y :=
      (Input2RegularizedHeightTests180.zeta_bounds h y).1
    have h_term1_nn : 0 ≤ Input2RegularizedHeightTests180.zeta_cutoff h y * (m_val / y) :=
      mul_nonneg h_zeta_nn (div_nonneg hm (le_of_lt hy))
    have h_inv_le : m_val / y ≤ (3 / h) * m_val := by
      rw [div_le_iff₀ hy]
      have h1 : 1 ≤ (3 / h) * y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hh]
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hm
      linarith
    linarith

/-- From integrability of `cutoff_mass h m` and `m`, deduce integrability of `m x / x 2`. -/
theorem integrable_div_height_of_cutoff_mass
    (nu : Measure X3) (hpos : ∀ᵐ x ∂nu, 0 < x 2)
    {h : ℝ} (hh : 0 < h) {m : X3 → ℝ}
    (hm : Integrable m nu) (hm0 : ∀ᵐ x ∂nu, 0 ≤ m x)
    (hcut : Integrable (cutoff_mass h m) nu) :
    Integrable (fun x : X3 => m x / x 2) nu := by
  have h_maj : Integrable (fun x : X3 => cutoff_mass h m x + (3 / h) * m x) nu :=
    hcut.add (hm.const_mul (3 / h))
  refine h_maj.mono'
    (Input2WeakMassRegularizedBound180.aestronglyMeasurable_div_height hm.aestronglyMeasurable) ?_
  filter_upwards [hpos, hm0] with x hx hm_x
  have h_div_nn : 0 ≤ m x / x 2 := div_nonneg hm_x (le_of_lt hx)
  rw [Real.norm_of_nonneg h_div_nn]
  exact collar_majorant_bound hh hx hm_x

theorem inverse_height_mass_of_weak_tests
  (h a : ℝ) (hh : 0 < h) (ha : 1 ≤ a)
  (m q b : X3 → ℝ) :
  let nu : Measure X3 := muX.restrict {x : X3 | x 2 < h}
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
  Integrable (fun x : X3 => m x / x 2) nu := by
  intro nu hm hq hb hm0 hb0 hqm hweak
  have hpos : ∀ᵐ x ∂nu, 0 < x 2 :=
    (Input2WeakMassRegularizedBound180.ae_height_mem_Ioo h).mono (fun _ hx => hx.1)
  obtain ⟨M, hM⟩ :=
    uniform_lintegral_bound_of_weak_tests h a hh ha m q b hm hq hb hm0 hb0 hqm hweak
  have hcut_a : Integrable (cutoff_mass_a h a m) nu :=
    integrable_cutoff_mass_a nu hpos h a ha m hm hm0
      (fun n => (hM n).1) (fun n => (hM n).2.2)
  have hcut : Integrable (cutoff_mass h m) nu :=
    integrable_cutoff_mass nu h a ha m hcut_a
  exact integrable_div_height_of_cutoff_mass nu hpos hh hm hm0 hcut

/-- Specialization of `inverse_height_mass_of_weak_tests` to `a = 1`
(diagonal scalar weak-test law). -/
theorem inverse_height_mass_of_weak_tests_at_one
  (h : ℝ) (hh : 0 < h)
  (m q b : X3 → ℝ) :
  let nu : Measure X3 := muX.restrict {x : X3 | x 2 < h}
  Integrable m nu →
  Integrable q nu →
  Integrable b nu →
  (∀ᵐ x ∂nu, 0 ≤ m x) →
  (∀ᵐ x ∂nu, 0 ≤ b x) →
  (∀ᵐ x ∂nu, |q x| ≤ m x) →
  (∀ phi : ℝ → ℝ,
    ContDiff ℝ ∞ phi → HasCompactSupport phi →
    tsupport phi ⊆ Ioo 0 h → (∀ y : ℝ, 0 ≤ phi y) →
      1 * (∫ x : X3, phi (x 2) * (m x / x 2) ∂nu) ≤
        -(∫ x : X3, deriv phi (x 2) * q x ∂nu) +
          (∫ x : X3, phi (x 2) * b x ∂nu)) →
  Integrable (fun x : X3 => m x / x 2) nu :=
  inverse_height_mass_of_weak_tests h 1 hh le_rfl m q b

/-- Specialization of `inverse_height_mass_of_weak_tests` to `a = 3 / 2`
(weighted off-diagonal weak-test law). -/
theorem inverse_height_mass_of_weak_tests_at_three_halves
  (h : ℝ) (hh : 0 < h)
  (m q b : X3 → ℝ) :
  let nu : Measure X3 := muX.restrict {x : X3 | x 2 < h}
  Integrable m nu →
  Integrable q nu →
  Integrable b nu →
  (∀ᵐ x ∂nu, 0 ≤ m x) →
  (∀ᵐ x ∂nu, 0 ≤ b x) →
  (∀ᵐ x ∂nu, |q x| ≤ m x) →
  (∀ phi : ℝ → ℝ,
    ContDiff ℝ ∞ phi → HasCompactSupport phi →
    tsupport phi ⊆ Ioo 0 h → (∀ y : ℝ, 0 ≤ phi y) →
      (3 / 2 : ℝ) * (∫ x : X3, phi (x 2) * (m x / x 2) ∂nu) ≤
        -(∫ x : X3, deriv phi (x 2) * q x ∂nu) +
          (∫ x : X3, phi (x 2) * b x ∂nu)) →
  Integrable (fun x : X3 => m x / x 2) nu :=
  inverse_height_mass_of_weak_tests h (3 / 2) hh (by norm_num) m q b

end Input2DirectSpatialWeakMass180
