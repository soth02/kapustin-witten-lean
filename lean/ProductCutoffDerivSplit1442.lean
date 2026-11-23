import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace Input2ProductCutoff428

theorem deriv_vanish_off (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1) :
    (∀ x ≤ (1 / 2 : ℝ), deriv ψ x = 0) ∧ (∀ x : ℝ, 1 ≤ x → deriv ψ x = 0) := by
  have hc : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hZ : IsClosed {x : ℝ | deriv ψ x = 0} := isClosed_eq hc continuous_const
  have hlo : Set.Iio (1 / 2 : ℝ) ⊆ {x : ℝ | deriv ψ x = 0} := by
    intro x hx
    have h : ψ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) (fun y hy => hψ0 y (le_of_lt hy))
    show deriv ψ x = 0
    rw [h.deriv_eq]
    exact deriv_const x 0
  have hhi : Set.Ioi (1 : ℝ) ⊆ {x : ℝ | deriv ψ x = 0} := by
    intro x hx
    have h : ψ =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun y hy => hψ1 y (le_of_lt hy))
    show deriv ψ x = 0
    rw [h.deriv_eq]
    exact deriv_const x 1
  have hlo' := hZ.closure_subset_iff.mpr hlo
  have hhi' := hZ.closure_subset_iff.mpr hhi
  rw [closure_Iio] at hlo'
  rw [closure_Ioi] at hhi'
  exact ⟨fun x hx => hlo' (Set.mem_Iic.mpr hx), fun x hx => hhi' (Set.mem_Ici.mpr hx)⟩

theorem product_cutoff_deriv_split (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hψ0 : ∀ x ≤ (1 / 2 : ℝ), ψ x = 0) (hψ1 : ∀ x : ℝ, 1 ≤ x → ψ x = 1)
    (hψnn : ∀ x, 0 ≤ ψ x) (hψle : ∀ x, ψ x ≤ 1)
    {L : ℝ} (hL : ∀ x, |deriv ψ x| ≤ L)
    {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 < R) (hR1 : R < 1)
    (hsep : ε < Real.sqrt (1 - R ^ 2)) :
    (∀ b : ℝ, deriv (fun b : ℝ => ψ (b / ε) * ψ ((1 - b ^ 2) / R ^ 2)) b =
      ε⁻¹ * deriv ψ (b / ε) +
        ψ (b / ε) * (deriv ψ ((1 - b ^ 2) / R ^ 2) * (-2 * b / R ^ 2))) ∧
    (∀ b, b ∉ Set.Ioo (Real.sqrt (1 - R ^ 2)) (Real.sqrt (1 - R ^ 2 / 4)) →
      ψ (b / ε) * (deriv ψ ((1 - b ^ 2) / R ^ 2) * (-2 * b / R ^ 2)) = 0) ∧
    (∀ b ∈ Set.Ioo (Real.sqrt (1 - R ^ 2)) (Real.sqrt (1 - R ^ 2 / 4)),
      |ψ (b / ε) * (deriv ψ ((1 - b ^ 2) / R ^ 2) * (-2 * b / R ^ 2))| ≤
        2 * L * b / (R * Real.sqrt (1 - b ^ 2))) ∧
    (∀ b : ℝ, b ∉ Set.Ioo (ε / 2) ε → ε⁻¹ * deriv ψ (b / ε) = 0) ∧
    (∀ b : ℝ, |ε⁻¹ * deriv ψ (b / ε)| ≤ L / ε) := by
  obtain ⟨hD0, hD1⟩ := deriv_vanish_off ψ hψ hψ0 hψ1
  have hR2 : 0 < R ^ 2 := pow_pos hR0 2
  have hR2lt : R ^ 2 < 1 := by nlinarith
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (hL 0)
  have hd : ∀ y, HasDerivAt ψ (deriv ψ y) y :=
    fun y => ((hψ.differentiable le_rfl) y).hasDerivAt
  -- positivity of `b` once `b / ε > 1/2`
  have hbpos : ∀ b : ℝ, 1 / 2 < b / ε → 0 < b := by
    intro b hb
    have h1 : 0 < b / ε * ε := mul_pos (by linarith) hε
    rwa [div_mul_cancel₀ b hε.ne'] at h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) derivative split
    intro b
    have h1 : HasDerivAt (fun b : ℝ => ψ (b / ε)) (deriv ψ (b / ε) * (1 / ε)) b :=
      (hd (b / ε)).comp b ((hasDerivAt_id' b).div_const ε)
    have h2 : HasDerivAt (fun b : ℝ => ψ ((1 - b ^ 2) / R ^ 2))
        (deriv ψ ((1 - b ^ 2) / R ^ 2) * (-2 * b / R ^ 2)) b := by
      have hc0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * b) b := by
        simpa using hasDerivAt_pow 2 b
      -- `HasDerivAt.const_sub` lives in `Deriv.Add`, outside the fixed skeleton imports;
      -- go through the Fréchet version (imported) and read off the derivative.
      have hc1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * b)) b := by
        have h := (hc0.hasFDerivAt.const_sub (1 : ℝ)).hasDerivAt
        simpa using h
      have hc2 : HasDerivAt (fun y : ℝ => (1 - y ^ 2) / R ^ 2) (-(2 * b) / R ^ 2) b :=
        hc1.div_const (R ^ 2)
      have h2' := HasDerivAt.comp (h := fun y : ℝ => (1 - y ^ 2) / R ^ 2) b
        (hd ((1 - b ^ 2) / R ^ 2)) hc2
      refine h2'.congr_deriv ?_
      ring
    have hP : HasDerivAt (fun b : ℝ => ψ (b / ε) * ψ ((1 - b ^ 2) / R ^ 2))
        (deriv ψ (b / ε) * (1 / ε) * ψ ((1 - b ^ 2) / R ^ 2) +
          ψ (b / ε) * (deriv ψ ((1 - b ^ 2) / R ^ 2) * (-2 * b / R ^ 2))) b :=
      h1.mul h2
    rw [hP.deriv]
    by_cases hz : deriv ψ (b / ε) = 0
    · rw [hz]
      ring
    · have hlt1 : b / ε < 1 := lt_of_not_le (fun h => hz (hD1 _ h))
      have hgt : 1 / 2 < b / ε := lt_of_not_le (fun h => hz (hD0 _ h))
      have hb0 : 0 < b := hbpos b hgt
      have hbε : b < ε := (div_lt_one hε).mp hlt1
      have hbsq : b ^ 2 < 1 - R ^ 2 := (Real.lt_sqrt hb0.le).mp (lt_trans hbε hsep)
      have hc1 : 1 ≤ (1 - b ^ 2) / R ^ 2 := by
        rw [le_div_iff₀ hR2]
        linarith
      rw [hψ1 _ hc1]
      ring
  · -- (2) the pole part vanishes off the shell
    intro b hb
    by_cases ha : b / ε ≤ 1 / 2
    · rw [hψ0 _ ha]
      ring
    · have hgt : 1 / 2 < b / ε := lt_of_not_le ha
      have hb0 : 0 < b := hbpos b hgt
      by_cases hlo : b ≤ Real.sqrt (1 - R ^ 2)
      · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - R ^ 2 by linarith)
        have hsq : b ^ 2 ≤ 1 - R ^ 2 := by
          nlinarith [mul_le_mul hlo hlo hb0.le (Real.sqrt_nonneg (1 - R ^ 2))]
        have hc1 : 1 ≤ (1 - b ^ 2) / R ^ 2 := by
          rw [le_div_iff₀ hR2]
          linarith
        rw [hD1 _ hc1]
        ring
      · have hlo' : Real.sqrt (1 - R ^ 2) < b := lt_of_not_le hlo
        have hhi : Real.sqrt (1 - R ^ 2 / 4) ≤ b := le_of_not_lt (fun h => hb ⟨hlo', h⟩)
        have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - R ^ 2 / 4 by linarith)
        have hsq : 1 - R ^ 2 / 4 ≤ b ^ 2 := by
          nlinarith [mul_le_mul hhi hhi (Real.sqrt_nonneg (1 - R ^ 2 / 4)) hb0.le]
        have hc : (1 - b ^ 2) / R ^ 2 ≤ 1 / 2 := by
          rw [div_le_iff₀ hR2]
          linarith
        rw [hD0 _ hc]
        ring
  · -- (3) the pole-shell bound with constant `2 * L`
    intro b hb
    obtain ⟨hb1, hb2⟩ := hb
    have hb0 : 0 < b := lt_of_le_of_lt (Real.sqrt_nonneg _) hb1
    have hsq1 : 1 - R ^ 2 < b ^ 2 := Real.lt_sq_of_sqrt_lt hb1
    have hsq2 : b ^ 2 < 1 - R ^ 2 / 4 := (Real.lt_sqrt hb0.le).mp hb2
    have hpos : 0 < 1 - b ^ 2 := by linarith
    have hsqrtpos : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.mpr hpos
    have hsqrtlt : Real.sqrt (1 - b ^ 2) < R := (Real.sqrt_lt' hR0).mpr (by linarith)
    have hk : |(-2 * b / R ^ 2)| = 2 * b / R ^ 2 := by
      rw [abs_of_neg (by
        have : 0 < 2 * b / R ^ 2 := div_pos (by linarith) hR2
        have he : -2 * b / R ^ 2 = -(2 * b / R ^ 2) := by ring
        rw [he]
        linarith)]
      ring
    have hψa : |ψ (b / ε)| ≤ 1 := by
      rw [abs_of_nonneg (hψnn _)]
      exact hψle _
    have hden : R * Real.sqrt (1 - b ^ 2) ≤ R ^ 2 := by
      calc R * Real.sqrt (1 - b ^ 2) ≤ R * R := mul_le_mul_of_nonneg_left hsqrtlt.le hR0.le
        _ = R ^ 2 := (sq R).symm
    calc |ψ (b / ε) * (deriv ψ ((1 - b ^ 2) / R ^ 2) * (-2 * b / R ^ 2))|
        = |ψ (b / ε)| * (|deriv ψ ((1 - b ^ 2) / R ^ 2)| * |(-2 * b / R ^ 2)|) := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (L * (2 * b / R ^ 2)) :=
          mul_le_mul hψa (mul_le_mul (hL _) (le_of_eq hk) (abs_nonneg _) hL0)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      _ = 2 * L * b / R ^ 2 := by ring
      _ ≤ 2 * L * b / (R * Real.sqrt (1 - b ^ 2)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (by norm_num) hL0) hb0.le)
            (mul_pos hR0 hsqrtpos) hden
  · -- (4) the equator part vanishes off `(ε/2, ε)`
    intro b hb
    by_cases hlo : b ≤ ε / 2
    · have hc : b / ε ≤ 1 / 2 := by
        rw [div_le_iff₀ hε]
        linarith
      rw [hD0 _ hc]
      ring
    · have hhi : ε ≤ b := le_of_not_lt (fun h => hb ⟨lt_of_not_le hlo, h⟩)
      have hc : 1 ≤ b / ε := by
        rw [le_div_iff₀ hε]
        linarith
      rw [hD1 _ hc]
      ring
  · -- (5) the equator part has size at most `L / ε`
    intro b
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
    calc ε⁻¹ * |deriv ψ (b / ε)| ≤ ε⁻¹ * L :=
          mul_le_mul_of_nonneg_left (hL _) (inv_nonneg.mpr hε.le)
      _ = L / ε := by ring

end Input2ProductCutoff428
