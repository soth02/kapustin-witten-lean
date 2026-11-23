/-
Branch zero-profile-bounds-lean-015 — the three separate full-interval
integrabilities (I1)(I2)(I3), proved GENERICALLY from the collar/bound package.

Route (STATEMENT.md 2.5): split `Ioo 0 1` into the zero collar `Ioo 0 (delta/2)`,
the compact middle `Icc (delta/2) hpole` and the bounded pole strip `Ico hpole 1`.
No signed-sum cancellation and no circular integrability premise is used.
-/
import ZeroPole092
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWThree015

open Set Filter Topology MeasureTheory

/-! ### 1. The three-piece cover of the interior. -/

theorem cover015 {a hpole : ℝ} (ha : 0 < a) (hah : a ≤ hpole) (hp1 : hpole < 1) :
    Ioo (0:ℝ) 1 ⊆ (Ioo (0:ℝ) a ∪ Icc a hpole) ∪ Ico hpole 1 := by
  intro x hx
  rcases lt_or_le x a with h | h
  · exact Or.inl (Or.inl ⟨hx.1, h⟩)
  · rcases le_or_lt x hpole with h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr ⟨le_of_lt h2, hx.2⟩

/-! ### 2. Collar-zero + compact-middle + bounded-pole ⇒ integrable on `Ioo 0 1`. -/

theorem piece_integrable015 {G : ℝ → ℝ} {a hpole b : ℝ}
    (ha : 0 < a) (hah : a ≤ hpole) (hp1 : hpole < 1)
    (hzero : ∀ x ∈ Ioo (0:ℝ) a, G x = 0)
    (hcont : ContinuousOn G (Ioo (0:ℝ) 1))
    (hbnd : ∀ x ∈ Ico hpole 1, |G x| ≤ b) :
    IntegrableOn G (Ioo (0:ℝ) 1) volume := by
  have hp0 : (0:ℝ) < hpole := lt_of_lt_of_le ha hah
  have h1 : IntegrableOn G (Ioo (0:ℝ) a) volume :=
    integrableOn_zero.congr_fun (fun x hx => (hzero x hx).symm) measurableSet_Ioo
  have hsub2 : Icc a hpole ⊆ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hp1⟩
  have h2 : IntegrableOn G (Icc a hpole) volume :=
    (hcont.mono hsub2).integrableOn_compact isCompact_Icc
  have hsub3 : Ico hpole 1 ⊆ Ioo (0:ℝ) 1 := fun x hx => ⟨lt_of_lt_of_le hp0 hx.1, hx.2⟩
  haveI : IsFiniteMeasure (volume.restrict (Ico hpole (1:ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  have hmeas : AEStronglyMeasurable G (volume.restrict (Ico hpole (1:ℝ))) :=
    (hcont.mono hsub3).aestronglyMeasurable measurableSet_Ico
  have h3 : IntegrableOn G (Ico hpole 1) volume := by
    refine (integrable_const b).mono' hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall ?_)
    intro x hx
    simpa only [Real.norm_eq_abs] using hbnd x hx
  exact ((h1.union h2).union h3).mono_set (cover015 ha hah hp1)

/-! ### 3. The three integrands, from the generic bound package. -/

theorem generic_three015 {F : ℝ → ℝ} {δ hpole C M : ℝ}
    (hδ0 : 0 < δ) (hδp : δ < hpole) (hp1 : hpole < 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hreg : ContDiffOn ℝ 1 F (Ioo (0:ℝ) 1))
    (hzero : ∀ h ∈ Ioo (0:ℝ) δ, F h = 0 ∧ deriv F h = 0)
    (hB : ∀ h ∈ Ico hpole 1, |F h| ≤ M)
    (hW : ∀ h ∈ Ico hpole 1, Real.sqrt (1 - h ^ 2) * |deriv F h| ≤ C) :
    IntegrableOn (fun h => (F h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv F h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv F h - F h / h) ^ 2)
      (Ioo (0:ℝ) 1) volume := by
  have hp0 : (0:ℝ) < hpole := lt_trans hδ0 hδp
  set a : ℝ := δ / 2 with hadef
  have ha : 0 < a := by positivity
  have hah : a ≤ hpole := by simp only [hadef]; linarith
  have hsubδ : Ioo (0:ℝ) a ⊆ Ioo (0:ℝ) δ := fun x hx => ⟨hx.1, by simp only [hadef] at hx; linarith [hx.2]⟩
  have hFc : ContinuousOn F (Ioo (0:ℝ) 1) := hreg.continuousOn
  have hDc : ContinuousOn (deriv F) (Ioo (0:ℝ) 1) :=
    hreg.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have hwc : ContinuousOn (fun h : ℝ => 1 - h ^ 2) (Ioo (0:ℝ) 1) :=
    (continuous_const.sub (continuous_pow 2)).continuousOn
  -- pointwise algebra on the pole strip
  have hsq : ∀ h ∈ Ico hpole (1:ℝ), Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := by
    intro h hh
    have hh0 : 0 < h := lt_of_lt_of_le hp0 hh.1
    exact Real.sq_sqrt (by nlinarith [hh.2])
  have hs1 : ∀ h ∈ Ico hpole (1:ℝ), Real.sqrt (1 - h ^ 2) ≤ 1 := by
    intro h hh
    have hh0 : 0 < h := lt_of_lt_of_le hp0 hh.1
    have : Real.sqrt (1 - h ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [hh.2])
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · -- (I1)
    refine piece_integrable015 (b := M ^ 2) ha hah hp1 ?_ (hFc.pow 2) ?_
    · intro x hx
      rw [(hzero x (hsubδ hx)).1]; ring
    · intro x hx
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2
  · -- (I2)
    refine piece_integrable015 (b := C ^ 2) ha hah hp1 ?_ (hwc.mul (hDc.pow 2)) ?_
    · intro x hx
      rw [(hzero x (hsubδ hx)).2]; ring
    · intro x hx
      have hexp : (1 - x ^ 2) * (deriv F x) ^ 2
          = (Real.sqrt (1 - x ^ 2) * |deriv F x|) ^ 2 := by
        rw [mul_pow, hsq x hx, sq_abs]
      rw [abs_of_nonneg (by rw [hexp]; exact sq_nonneg _), hexp]
      exact pow_le_pow_left₀ (by positivity) (hW x hx) 2
  · -- (I3)
    have hdivc : ContinuousOn (fun h : ℝ => F h / h) (Ioo (0:ℝ) 1) :=
      hFc.div continuousOn_id (fun x hx => ne_of_gt hx.1)
    refine piece_integrable015 (b := (C + M / hpole) ^ 2) ha hah hp1 ?_
      (hwc.mul ((hDc.sub hdivc).pow 2)) ?_
    · intro x hx
      rw [(hzero x (hsubδ hx)).1, (hzero x (hsubδ hx)).2]; ring
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hp0 hx.1
      set A : ℝ := Real.sqrt (1 - x ^ 2) with hAdef
      have hA0 : 0 ≤ A := Real.sqrt_nonneg _
      have hA1 : A ≤ 1 := hs1 x hx
      have hexp : (1 - x ^ 2) * (deriv F x - F x / x) ^ 2
          = (A * (deriv F x - F x / x)) ^ 2 := by
        rw [mul_pow, hsq x hx]
      have key : |A * (deriv F x - F x / x)| ≤ C + M / hpole := by
        have e1 : |A * (deriv F x - F x / x)| = A * |deriv F x - F x / x| := by
          rw [abs_mul, abs_of_nonneg hA0]
        have e2 : A * |deriv F x - F x / x| ≤ A * |deriv F x| + A * (|F x| / x) := by
          have := abs_sub (deriv F x) (F x / x)
          have hab : |deriv F x - F x / x| ≤ |deriv F x| + |F x / x| :=
            abs_sub _ _
          have habx : |F x / x| = |F x| / x := by
            rw [abs_div, abs_of_pos hx0]
          nlinarith [hab, habx, abs_nonneg (deriv F x), abs_nonneg (F x)]
        have hAF : A * |F x| ≤ M := by
          nlinarith [abs_nonneg (F x), hB x hx, hA0, hA1, hM]
        have e3 : A * (|F x| / x) ≤ M / hpole := by
          rw [← mul_div_assoc, div_le_div_iff hx0 hp0]
          nlinarith [hAF, hx.1, hp0, hM, mul_nonneg hA0 (abs_nonneg (F x))]
        rw [e1]
        linarith [hW x hx, e2, e3]
      rw [abs_of_nonneg (by rw [hexp]; exact sq_nonneg _), hexp, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) key 2

end KWThree015
