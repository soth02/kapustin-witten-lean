import Input2HeightCutoffMainLimit162
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
set_option autoImplicit false
open Set KWSeamm280
open scoped ContDiff
namespace Input2HeightCutoffProfile165

/-! Helpers. The profile is `b0 t = Real.smoothTransition (t - 1)` (Written415 PROOF.md:178);
its height rescaling is `theta_delta x = b0 (x 2 / delta)` on `X3 = Fin 3 → ℝ`. -/

theorem profile_contDiff {n : ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => Real.smoothTransition (t - 1)) := by
  have h : ContDiff ℝ n (fun t : ℝ => t - 1) := contDiff_id.sub contDiff_const
  exact Real.smoothTransition.contDiff.comp h

theorem profile_differentiable :
    Differentiable ℝ (fun t : ℝ => Real.smoothTransition (t - 1)) :=
  (profile_contDiff (n := ⊤)).differentiable (mod_cast le_top)

theorem profile_continuous_deriv :
    Continuous (deriv (fun t : ℝ => Real.smoothTransition (t - 1))) :=
  (profile_contDiff (n := ⊤)).continuous_deriv (mod_cast le_top)

/-- Flat on the closed half-line `t ≤ 1` (face `t = 1` included): the profile is at its
global minimum `0` there, so Fermat gives a zero derivative. -/
theorem profile_deriv_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) :
    deriv (fun t : ℝ => Real.smoothTransition (t - 1)) t = 0 := by
  have hmin : IsLocalMin (fun t : ℝ => Real.smoothTransition (t - 1)) t := by
    show ∀ᶠ y in nhds t, Real.smoothTransition (t - 1) ≤ Real.smoothTransition (y - 1)
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)]
    exact Real.smoothTransition.nonneg _
  exact hmin.deriv_eq_zero

/-- Flat on the closed half-line `2 ≤ t` (face `t = 2` included): the profile is at its
global maximum `1` there. -/
theorem profile_deriv_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    deriv (fun t : ℝ => Real.smoothTransition (t - 1)) t = 0 := by
  have hmax : IsLocalMax (fun t : ℝ => Real.smoothTransition (t - 1)) t := by
    show ∀ᶠ y in nhds t, Real.smoothTransition (y - 1) ≤ Real.smoothTransition (t - 1)
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith)]
    exact Real.smoothTransition.le_one _
  exact hmax.deriv_eq_zero

/-- One global bound `D` for `|b0'|`: the continuous derivative is bounded on compact `[1, 2]`
and vanishes outside it. -/
theorem profile_deriv_bound :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ t : ℝ, |deriv (fun t : ℝ => Real.smoothTransition (t - 1)) t| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc (1 : ℝ) 2)).bddAbove_image
    profile_continuous_deriv.abs.continuousOn
  have hDt : ∀ t ∈ Icc (1 : ℝ) 2,
      |deriv (fun t : ℝ => Real.smoothTransition (t - 1)) t| ≤ D :=
    fun t ht => hD (mem_image_of_mem _ ht)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hDt 1 ⟨le_rfl, by norm_num⟩)
  refine ⟨D, hD0, fun t => ?_⟩
  by_cases h1 : t ≤ 1
  · rw [profile_deriv_eq_zero_of_le_one h1, abs_zero]; exact hD0
  by_cases h2 : 2 ≤ t
  · rw [profile_deriv_eq_zero_of_two_le h2, abs_zero]; exact hD0
  exact hDt t ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩

/-- Real chain rule through the normal coordinate `x 2` of `X3`. -/
theorem comp_height_hasFDerivAt {g : ℝ → ℝ} (hg : Differentiable ℝ g) (delta : ℝ) (x : X3) :
    HasFDerivAt (fun x : X3 => g (x 2 / delta))
      ((deriv g (x 2 / delta) * (1 / delta)) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3))) x := by
  have hs : HasDerivAt (fun s : ℝ => g (s / delta)) (deriv g (x 2 / delta) * (1 / delta)) (x 2) :=
    (hg (x 2 / delta)).hasDerivAt.comp (x 2) ((hasDerivAt_id (x 2)).div_const delta)
  have hp : HasFDerivAt (fun y : X3 => y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)) x :=
    hasFDerivAt_apply 2 x
  have h := hs.comp_hasFDerivAt x hp
  exact h

/-- Coordinate formula for every direction `v` (no Euclidean identity; only `v 2` enters). -/
theorem comp_height_fderiv_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) (delta : ℝ) (x v : X3) :
    fderiv ℝ (fun x : X3 => g (x 2 / delta)) x v = deriv g (x 2 / delta) * (1 / delta) * v 2 := by
  rw [(comp_height_hasFDerivAt hg delta x).fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rfl

theorem smooth_step_cutoff_family :
  let b0 : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  ContDiff ℝ ∞ b0 ∧
    (∀ t : ℝ, |b0 t| ≤ 1) ∧
    (∀ t : ℝ, t ≤ 1 → b0 t = 0) ∧
    (∀ t : ℝ, 2 ≤ t → b0 t = 1) ∧
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ delta : ℝ, 0 < delta →
        let theta : X3 → ℝ := fun x => b0 (x 2 / delta)
        ContDiff ℝ ∞ theta ∧
          (∃ C : ℝ, ∀ x : X3, |theta x| ≤ C ∧
            ∀ j : Fin 3, |fderiv ℝ theta x (Pi.single j 1)| ≤ C) ∧
          (∀ x : X3, x 2 ≤ delta → theta x = 0) ∧
          (∀ x : X3, ∀ j : Fin 2,
            fderiv ℝ theta x (Pi.single j.castSucc 1) = 0) ∧
          (∀ x : X3, x 2 ≤ delta ∨ 2 * delta ≤ x 2 →
            fderiv ℝ theta x (Pi.single (2 : Fin 3) 1) = 0) ∧
          (∀ x : X3, 0 < x 2 →
            |x 2 * fderiv ℝ theta x (Pi.single (2 : Fin 3) 1)| ≤ B) := by
  intro b0
  have hb : ContDiff ℝ ∞ b0 := profile_contDiff
  have hdiff : Differentiable ℝ b0 := profile_differentiable
  have hlow : ∀ t : ℝ, t ≤ 1 → deriv b0 t = 0 := fun t ht => profile_deriv_eq_zero_of_le_one ht
  have hhigh : ∀ t : ℝ, 2 ≤ t → deriv b0 t = 0 := fun t ht => profile_deriv_eq_zero_of_two_le ht
  obtain ⟨D, hD0, hD⟩ := profile_deriv_bound
  have hDb : ∀ t : ℝ, |deriv b0 t| ≤ D := hD
  have hval : ∀ t : ℝ, |b0 t| ≤ 1 := fun t => by
    show |Real.smoothTransition (t - 1)| ≤ 1
    exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (t - 1)],
      Real.smoothTransition.le_one _⟩
  refine ⟨hb, hval, fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun t ht => Real.smoothTransition.one_of_one_le (by linarith), 2 * D, by linarith, ?_⟩
  intro delta hdelta theta
  have hfd : ∀ x v : X3, fderiv ℝ theta x v = deriv b0 (x 2 / delta) * (1 / delta) * v 2 :=
    fun x v => comp_height_fderiv_apply hdiff delta x v
  have hinv : 0 < 1 / delta := one_div_pos.mpr hdelta
  refine ⟨hb.comp ((contDiff_apply ℝ ℝ (2 : Fin 3)).div_const delta), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1 + D / delta, fun x => ⟨?_, fun j => ?_⟩⟩
    · have hDd : 0 ≤ D / delta := div_nonneg hD0 hdelta.le
      exact (hval (x 2 / delta)).trans (by linarith)
    · rw [hfd]
      have hs : |(Pi.single j (1 : ℝ) : X3) 2| ≤ 1 := by
        by_cases hj : (2 : Fin 3) = j
        · subst hj; simp
        · rw [Pi.single_eq_of_ne hj]; simp
      rw [abs_mul, abs_mul, abs_of_pos hinv]
      have h1 : |deriv b0 (x 2 / delta)| * (1 / delta) * |(Pi.single j (1 : ℝ) : X3) 2|
          ≤ D * (1 / delta) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hDb _) hinv.le) hs (abs_nonneg _)
          (mul_nonneg hD0 hinv.le)
      have h2 : D * (1 / delta) * 1 = D / delta := by ring
      have hDd : 0 ≤ D / delta := div_nonneg hD0 hdelta.le
      linarith
  · intro x hx
    show Real.smoothTransition (x 2 / delta - 1) = 0
    have h : x 2 / delta ≤ 1 := (div_le_one hdelta).mpr hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro x j
    have hne : (2 : Fin 3) ≠ j.castSucc := by fin_cases j <;> decide
    rw [hfd, Pi.single_eq_of_ne hne, mul_zero]
  · intro x hx
    rw [hfd]
    have hz : deriv b0 (x 2 / delta) = 0 := by
      rcases hx with hx | hx
      · exact hlow _ ((div_le_one hdelta).mpr hx)
      · exact hhigh _ ((le_div_iff₀ hdelta).mpr hx)
    rw [hz, zero_mul, zero_mul]
  · intro x hx
    rw [hfd]
    have ht : 0 < x 2 / delta := div_pos hx hdelta
    have heq : x 2 * (deriv b0 (x 2 / delta) * (1 / delta) * (Pi.single (2 : Fin 3) (1 : ℝ) : X3) 2)
        = x 2 / delta * deriv b0 (x 2 / delta) := by
      rw [Pi.single_eq_same]; ring
    rw [heq, abs_mul, abs_of_pos ht]
    by_cases h2 : 2 ≤ x 2 / delta
    · rw [hhigh _ h2, abs_zero, mul_zero]; linarith
    · exact mul_le_mul (not_le.mp h2).le (hDb _) (abs_nonneg _) (by norm_num)

/-! T4 and non-vacuity corollaries (consumers of the exported family only). -/

/-- Equality face `x 2 = delta` of the normal-derivative clause. -/
theorem normal_deriv_zero_at_lower_face (delta : ℝ) (hdelta : 0 < delta) (x : X3)
    (hx : x 2 = delta) :
    fderiv ℝ (fun x : X3 => Real.smoothTransition (x 2 / delta - 1)) x
      (Pi.single (2 : Fin 3) 1) = 0 := by
  obtain ⟨-, -, -, -, B, -, hfam⟩ := smooth_step_cutoff_family
  exact (hfam delta hdelta).2.2.2.2.1 x (Or.inl hx.le)

/-- Equality face `x 2 = 2 * delta` of the normal-derivative clause. -/
theorem normal_deriv_zero_at_upper_face (delta : ℝ) (hdelta : 0 < delta) (x : X3)
    (hx : x 2 = 2 * delta) :
    fderiv ℝ (fun x : X3 => Real.smoothTransition (x 2 / delta - 1)) x
      (Pi.single (2 : Fin 3) 1) = 0 := by
  obtain ⟨-, -, -, -, B, -, hfam⟩ := smooth_step_cutoff_family
  exact (hfam delta hdelta).2.2.2.2.1 x (Or.inr hx.ge)

/-- Non-vacuity: the exported profile is not constant (`b0 1 = 0`, `b0 2 = 1`). -/
theorem profile_nonconstant :
    Real.smoothTransition ((1 : ℝ) - 1) = 0 ∧ Real.smoothTransition ((2 : ℝ) - 1) = 1 := by
  obtain ⟨-, -, h0, h1, -⟩ := smooth_step_cutoff_family
  exact ⟨h0 1 le_rfl, h1 2 le_rfl⟩
end Input2HeightCutoffProfile165
