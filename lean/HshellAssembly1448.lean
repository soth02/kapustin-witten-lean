import ShellSplit1443Consumer
import ProductCutoffBinders1442
import ProductCutoffDerivSplit1442
import PoleCutoffBound1441

set_option autoImplicit false

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace Input2HshellAssembly437

/-- The literal equator and pole parts of the derivative of the 1442 product cutoff satisfy the
split binders `hec, hqc, he0, hq0, hsplit` of `ShellSplit1443Consumer.defect_lintegral_zero_of_split`. -/
theorem literal_split_binders (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    (hψnn : ∀ x, 0 ≤ ψ x) (hψle : ∀ x, ψ x ≤ 1)
    {L : ℝ} (hL : ∀ x, |deriv ψ x| ≤ L)
    (ε R : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (nhds 0))
    (hR0 : ∀ n, 0 < R n) (hRlim : Tendsto R atTop (nhds 0)) :
    (∀ n, Continuous (fun b : ℝ => (ε n)⁻¹ * deriv ψ (b / ε n))) ∧
    (∀ n, Continuous (fun b : ℝ =>
      ψ (b / ε n) * (deriv ψ ((1 - b ^ 2) / R n ^ 2) * (-2 * b / R n ^ 2)))) ∧
    (∀ᶠ n in atTop, ∃ a' c' : ℝ, 0 < a' ∧ c' < 1 ∧
      ∀ b, b ∉ Set.Ioo a' c' → (ε n)⁻¹ * deriv ψ (b / ε n) = 0) ∧
    (∀ᶠ n in atTop, ∃ a' c' : ℝ, 0 < a' ∧ c' < 1 ∧
      ∀ b, b ∉ Set.Ioo a' c' →
        ψ (b / ε n) * (deriv ψ ((1 - b ^ 2) / R n ^ 2) * (-2 * b / R n ^ 2)) = 0) ∧
    (∀ᶠ n in atTop, ∀ b, deriv (fun b : ℝ => ψ (b / ε n) * ψ ((1 - b ^ 2) / R n ^ 2)) b =
      (ε n)⁻¹ * deriv ψ (b / ε n) +
        ψ (b / ε n) * (deriv ψ ((1 - b ^ 2) / R n ^ 2) * (-2 * b / R n ^ 2))) := by
  have hψc : Continuous ψ := hψ.continuous
  have hψ'c : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hR1 : ∀ᶠ n in atTop, R n < 1 := hRlim.eventually (gt_mem_nhds one_pos)
  have hε2 : ∀ᶠ n in atTop, ε n < 1 / 2 := hεlim.eventually (gt_mem_nhds (by norm_num))
  have hsq : Tendsto (fun n => Real.sqrt (1 - R n ^ 2)) atTop (nhds 1) := by
    have h : Tendsto (fun n => 1 - R n ^ 2) atTop (nhds (1 - 0 ^ 2)) :=
      tendsto_const_nhds.sub (hRlim.pow 2)
    have h2 := (Real.continuous_sqrt.tendsto _).comp h
    simpa using h2
  have hsq2 : ∀ᶠ n in atTop, 1 / 2 < Real.sqrt (1 - R n ^ 2) :=
    hsq.eventually (lt_mem_nhds (by norm_num))
  have hgood : ∀ᶠ n in atTop, R n < 1 ∧ ε n < Real.sqrt (1 - R n ^ 2) := by
    filter_upwards [hR1, hε2, hsq2] with n h1 h2 h3
    exact ⟨h1, h2.trans h3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact continuous_const.mul (hψ'c.comp (continuous_id.div_const _))
  · intro n
    exact (hψc.comp (continuous_id.div_const _)).mul
      ((hψ'c.comp ((continuous_const.sub (continuous_id.pow 2)).div_const _)).mul
        ((continuous_const.mul continuous_id).div_const _))
  · filter_upwards [hgood, hε2] with n hn hn2
    obtain ⟨-, -, -, h4, -⟩ := Input2ProductCutoff428.product_cutoff_deriv_split ψ hψ hψ0 hψ1
      hψnn hψle hL (hε0 n) (hR0 n) hn.1 hn.2
    exact ⟨ε n / 2, ε n, half_pos (hε0 n), by linarith, h4⟩
  · filter_upwards [hgood] with n hn
    obtain ⟨-, h2, -, -, -⟩ := Input2ProductCutoff428.product_cutoff_deriv_split ψ hψ hψ0 hψ1
      hψnn hψle hL (hε0 n) (hR0 n) hn.1 hn.2
    have hg := PoleCutoffBound1441.geometry (hR0 n) hn.1
    exact ⟨Real.sqrt (1 - R n ^ 2), Real.sqrt (1 - R n ^ 2 / 4), hg.1, hg.2.2, h2⟩
  · filter_upwards [hgood] with n hn
    exact (Input2ProductCutoff428.product_cutoff_deriv_split ψ hψ hψ0 hψ1
      hψnn hψle hL (hε0 n) (hR0 n) hn.1 hn.2).1

theorem defect_zero_of_product_cutoff {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A B A' : ℝ → F →L[ℝ] F) (v v' : ℝ → F) (μ : ℂ)
    (hAd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' b) b)
    (hvd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' b) b)
    (hA : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : F, ⟪A b x, y⟫_ℂ = -⟪x, A b y⟫_ℂ)
    (hB : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x : F, ⟪B b x, x⟫_ℂ - ⟪x, B b x⟫_ℂ = -⟪x, A' b x⟫_ℂ)
    (heq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (v' b) + B b (v b) = μ • v b)
    (hμ : μ.im ≠ 0)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    (hψnn : ∀ x, 0 ≤ ψ x) (hψle : ∀ x, ψ x ≤ 1)
    {L : ℝ} (hL : ∀ x, |deriv ψ x| ≤ L)
    (ε R : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (nhds 0))
    (hR0 : ∀ n, 0 < R n) (hRlim : Tendsto R atTop (nhds 0))
    (hel : Tendsto (fun n => ∫ t, ((((ε n)⁻¹ * deriv ψ (t / ε n)) : ℝ) : ℂ) *
      ⟪v t, A t (v t)⟫_ℂ) atTop (nhds 0))
    (hql : Tendsto (fun n => ∫ t, ((ψ (t / ε n) * (deriv ψ ((1 - t ^ 2) / R n ^ 2) *
      (-2 * t / R n ^ 2)) : ℝ) : ℂ) * ⟪v t, A t (v t)⟫_ℂ) atTop (nhds 0)) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖v t‖ ^ 2) = 0 := by
  obtain ⟨hχ, hχc, hχs, hχ0, hχ1⟩ := Input2ProductCutoff428.product_cutoff_binders ψ hψ hψ0 hψ1
    hψnn ε R hε0 hR0 hεlim hRlim
    (fun n b => ψ (b / ε n) * ψ ((1 - b ^ 2) / R n ^ 2)) (fun _ _ => rfl)
  obtain ⟨hec, hqc, he0, hq0, hsplit⟩ :=
    literal_split_binders ψ hψ hψ0 hψ1 hψnn hψle hL ε R hε0 hεlim hR0 hRlim
  exact ShellSplit1443Consumer.defect_lintegral_zero_of_split A B A' v v' μ hAd hvd hA hB heq hμ
    (fun n b => ψ (b / ε n) * ψ ((1 - b ^ 2) / R n ^ 2))
    (fun n b => (ε n)⁻¹ * deriv ψ (b / ε n))
    (fun n b => ψ (b / ε n) * (deriv ψ ((1 - b ^ 2) / R n ^ 2) * (-2 * b / R n ^ 2)))
    hχ hχc hχs hχ0 hχ1 hec hqc he0 hq0 hsplit hel hql

end Input2HshellAssembly437
