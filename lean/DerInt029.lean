/-
zero-derivative-integrability-029 / DerInt029 (target Z0-PASS-DER-INT-Lean, partial).

Owned results, all on the ORIGINAL domain `q : Pair084`, `PairCore084 q`, `0 < r`, `Mode084 0 q r`,
heights `Ioo 0 1` with `volume`:

  1. the integrable inverse-square-root pole majorant `1 / sq096` on every `Ico hpole 1`, and the
     collar / compact-middle / `K / sq096`-pole assembly lemma (`piece_integrable_pole029`);
  2. `D010 q r` is `IntegrableOn (Ioo 0 1) volume`, as the sum of the 48 accepted 015
     `p * (deriv F)^2` integrabilities (`du086` / `dv086` are the literal coordinate derivatives, rfl);
  3. the literal `deriv (current009 0 q r)` is `IntegrableOn (Ioo 0 1) volume`: collar zero from the
     015 collar, compact middle from the accepted 014 identity `deriv J = f - D - Ru - Rv` (continuous
     on `Ioo 0 1`), pole region from `|deriv J| <= 576 * (40*C*M + 184*M^2) / sq096` with the C020
     bounds `|B096| <= 10`, `sq096 * |Bp009| <= 92` and the 015 constants.

Suppliers (exact accepted modules only): BoundsConsumer015, ZeroCompact014, PoleCoefficients020,
CompactData010 (via ZeroCompact014), PhysicalData096, FullQJoin027 (imported for the consumer; the
weighted-Gram block clauses are NOT delivered in this module).  No sign, endpoint or existence claim.
-/
import FullQJoin027
import ZeroCompact014
import BoundsConsumer015
import PoleCoefficients020
import PhysicalData096
import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section
namespace KWDerInt029
open Set Filter MeasureTheory
open KWInteger084 KWData086 KWCurrent009 KWCompact010 KWPhysK2096 KWBounds015 KWThree015
open KWZeroCompact014 KWPoleCoefficients020

/-! ### 1. The integrable inverse-square-root pole majorant -/

theorem sq096_pos029 {h : ℝ} (h0 : 0 ≤ h) (h1 : h < 1) : 0 < sq096 h := by
  unfold sq096; exact Real.sqrt_pos.2 (by nlinarith)

theorem sq096_nonneg029 (h : ℝ) : 0 ≤ sq096 h := Real.sqrt_nonneg _

theorem inv_sq096_le029 {hpole h : ℝ} (hp0 : 0 ≤ hpole) (hh : h ∈ Ico hpole 1) :
    1 / sq096 h ≤ (1 - h) ^ (-(1 / 2 : ℝ)) := by
  have h0 : 0 ≤ h := hp0.trans hh.1
  have h1 : h < 1 := hh.2
  have hpos : 0 < 1 - h := by linarith
  rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← one_div]
  apply one_div_le_one_div_of_le (Real.sqrt_pos.2 hpos)
  unfold sq096
  exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h0 hpos.le])

theorem integrableOn_pole_rpow029 {hpole : ℝ} (hp1 : hpole < 1) :
    IntegrableOn (fun h : ℝ => (1 - h) ^ (-(1 / 2 : ℝ))) (Ico hpole 1) volume := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 (1 - hpole) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := h1.comp_sub_left 1
  simp only [sub_zero, sub_sub_cancel] at h2
  have h3 : IntegrableOn (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) (Ioc hpole 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hp1.le).1 h2.symm
  exact h3.congr_set_ae Ico_ae_eq_Ioc

/-- **Gate object.** `1 / sq096` is integrable on every pole interval `Ico hpole 1`, `0 ≤ hpole < 1`. -/
theorem integrableOn_inv_sq096029 {hpole : ℝ} (hp0 : 0 ≤ hpole) (hp1 : hpole < 1) :
    IntegrableOn (fun h : ℝ => 1 / sq096 h) (Ico hpole 1) volume := by
  have hcont : ContinuousOn (fun h : ℝ => 1 / sq096 h) (Ico hpole 1) := by
    apply ContinuousOn.div continuousOn_const
    · unfold sq096
      exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
    · intro h hh; exact (sq096_pos029 (hp0.trans hh.1) hh.2).ne'
  refine Integrable.mono' (integrableOn_pole_rpow029 hp1)
    (hcont.aestronglyMeasurable measurableSet_Ico) ?_
  refine (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall ?_)
  intro h hh
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (sq096_nonneg029 h))]
  exact inv_sq096_le029 hp0 hh

/-- Collar-zero + continuous compact middle + `K / sq096` pole bound ⇒ integrable on `Ioo 0 1`.
`piece_integrable015` only admits a CONSTANT pole bound; this is the `1/s` version. -/
theorem piece_integrable_pole029 {G : ℝ → ℝ} {a hpole K : ℝ}
    (ha : 0 < a) (hah : a ≤ hpole) (hp1 : hpole < 1)
    (hzero : ∀ x ∈ Ioo (0:ℝ) a, G x = 0)
    (hcont : ContinuousOn G (Ioo (0:ℝ) 1))
    (hbnd : ∀ x ∈ Ico hpole 1, |G x| ≤ K / sq096 x) :
    IntegrableOn G (Ioo (0:ℝ) 1) volume := by
  have hp0 : (0:ℝ) < hpole := lt_of_lt_of_le ha hah
  have h1 : IntegrableOn G (Ioo (0:ℝ) a) volume :=
    integrableOn_zero.congr_fun (fun x hx => (hzero x hx).symm) measurableSet_Ioo
  have hsub2 : Icc a hpole ⊆ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hp1⟩
  have h2 : IntegrableOn G (Icc a hpole) volume :=
    (hcont.mono hsub2).integrableOn_compact isCompact_Icc
  have hsub3 : Ico hpole 1 ⊆ Ioo (0:ℝ) 1 := fun x hx => ⟨lt_of_lt_of_le hp0 hx.1, hx.2⟩
  have hmaj : IntegrableOn (fun x : ℝ => K / sq096 x) (Ico hpole 1) volume := by
    have := Integrable.const_mul (integrableOn_inv_sq096029 hp0.le hp1) K
    simpa only [mul_one_div] using this
  have h3 : IntegrableOn G (Ico hpole 1) volume := by
    refine Integrable.mono' hmaj ((hcont.mono hsub3).aestronglyMeasurable measurableSet_Ico) ?_
    refine (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall ?_)
    intro x hx
    simpa only [Real.norm_eq_abs] using hbnd x hx
  exact ((h1.union h2).union h3).mono_set (cover015 ha hah hp1)

/-! ### 2. The finite bilinear bound -/

theorem Qf_abs_le029 {x y : Fin 24 → ℝ} {M : Fin 24 → Fin 24 → ℝ} {X B Y : ℝ}
    (hx : ∀ i, |x i| ≤ X) (hM : ∀ i j, |M i j| ≤ B) (hy : ∀ j, |y j| ≤ Y)
    (hX : 0 ≤ X) (hB : 0 ≤ B) (_hY : 0 ≤ Y) :
    |Qf009 x M y| ≤ 576 * (X * B * Y) := by
  unfold Qf009
  calc |∑ i : Fin 24, ∑ j : Fin 24, x i * M i j * y j|
      ≤ ∑ i : Fin 24, |∑ j : Fin 24, x i * M i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 24, ∑ j : Fin 24, |x i * M i j * y j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 24, ∑ j : Fin 24, X * B * Y := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hx i) (hM i j) (abs_nonneg _) hX) (hy j) (abs_nonneg _)
          (mul_nonneg hX hB)
    _ = 576 * (X * B * Y) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

theorem Qf_zero_left029 {x y : Fin 24 → ℝ} {M : Fin 24 → Fin 24 → ℝ} (hx : ∀ i, x i = 0) :
    Qf009 x M y = 0 := by
  unfold Qf009
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [hx i]; ring

/-! ### 3. `D010` integrability from the 48 accepted 015 clauses -/

theorem du_eq029 (q : Pair084) (r h : ℝ) (i : Fin 24) :
    du086 q r h i = deriv (fun t : ℝ => uMer086 q r t i) h := rfl
theorem dv_eq029 (q : Pair084) (r h : ℝ) (i : Fin 24) :
    dv086 q r h i = deriv (fun t : ℝ => vMer086 q r t i) h := rfl

theorem D010_eq029 (q : Pair084) (r : ℝ) :
    (fun h : ℝ => D010 q r h)
      = fun h : ℝ => (∑ j : Fin 24, (1 - h ^ 2) * (du086 q r h j) ^ 2)
          + ∑ j : Fin 24, (1 - h ^ 2) * (dv086 q r h j) ^ 2 := by
  funext h
  simp only [D010, p096, Finset.mul_sum, mul_add]

/-- **Required output 1.**  `D010` is integrable on the original interval. -/
theorem D010_integrable029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    IntegrableOn (fun h : ℝ => D010 q r h) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨δ, hpole, C, M, -, -, -, -, -, hu⟩ := real_bounds015 q hq r hr hm
  obtain ⟨δ', hpole', C', M', -, -, -, -, -, hv⟩ := imag_bounds015 q hq r hr hm
  have hU : ∀ j : Fin 24,
      IntegrableOn (fun h : ℝ => (1 - h ^ 2) * (du086 q r h j) ^ 2) (Ioo (0:ℝ) 1) volume := by
    intro j; have h := hu j; dsimp only at h; exact h.2.2.2.2.2.1
  have hV : ∀ j : Fin 24,
      IntegrableOn (fun h : ℝ => (1 - h ^ 2) * (dv086 q r h j) ^ 2) (Ioo (0:ℝ) 1) volume := by
    intro j; have h := hv j; dsimp only at h; exact h.2.2.2.2.2.1
  rw [D010_eq029]
  exact (integrable_finset_sum Finset.univ fun j _ => hU j).add
    (integrable_finset_sum Finset.univ fun j _ => hV j)

/-! ### 4. The literal current derivative at mode zero -/

theorem derivJ_formula029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) :
    deriv (fun t : ℝ => current009 0 q r t) h
      = 2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
        + 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
        + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
        + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h) := by
  rw [(zero_current_hasDeriv014 q r h hq h0 h1).deriv]
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]

/-- Compact-middle continuity, from the accepted 014 identity `deriv J = f - D - Ru - Rv`. -/
theorem derivJ_continuousOn029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    ContinuousOn (fun h : ℝ => deriv (fun t : ℝ => current009 0 q r t) h) (Ioo (0:ℝ) 1) := by
  have hc : ContinuousOn (fun h : ℝ => KWProfileData090.profileDensity090 0 q r h
      - D010 q r h - Ru010 q r h - Rv010 q r h) (Ioo (0:ℝ) 1) :=
    (((KWLaneC090.profileDensity_continuousOn090 q hq 0 r hr).sub
      (continuousOn_D014 q hq r)).sub (continuousOn_Ru014 q hq r)).sub (continuousOn_Rv014 q hq r)
  refine hc.congr ?_
  intro h hh
  exact (zero_current_derivative014 q r h hq hr hm hh.1 hh.2).deriv

/-- **Required output 3, pole bound.**  On a common pole region `Ico hp 1` with `1/2 ≤ hp`, the
actual `Qf009 u (Bp009 h) u` summand and the full `deriv J` obey `K / sq096` bounds with the C020
constants `10`, `92` and the 015 constants. -/
theorem summand_pole_bound029 {x : ℝ → Fin 24 → ℝ} {M₀ hp : ℝ} (hhalf : (1/2:ℝ) ≤ hp)
    (hx : ∀ j, ∀ h ∈ Ico hp 1, |x h j| ≤ M₀) (hM : 0 ≤ M₀) :
    ∀ h ∈ Ico hp 1, |Qf009 (x h) (Bp009 h) (x h)| ≤ 576 * (92 * M₀ ^ 2) / sq096 h := by
  intro h hh
  have hs : 0 < sq096 h := sq096_pos029 (by linarith [hh.1]) hh.2
  have hBp : ∀ i j, |Bp009 h i j| ≤ 92 / sq096 h := fun i j =>
    (le_div_iff₀ hs).2 (by rw [mul_comm]; exact poleCoefficients020.Bp_bound (hhalf.trans hh.1) hh.2 i j)
  have := Qf_abs_le029 (hx · h hh) hBp (hx · h hh) hM (div_nonneg (by norm_num) hs.le) hM
  calc |Qf009 (x h) (Bp009 h) (x h)| ≤ 576 * (M₀ * (92 / sq096 h) * M₀) := this
    _ = 576 * (92 * M₀ ^ 2) / sq096 h := by field_simp; ring

/-- **Required output 3.**  The literal zero-mode current derivative is integrable on `Ioo 0 1`. -/
theorem derivJ_integrable029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    IntegrableOn (fun h : ℝ => deriv (fun t : ℝ => current009 0 q r t) h) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hu⟩ := real_bounds015 q hq r hr hm
  obtain ⟨δ', hpole', C', M', hδ0', hδp', hp1', hC', hM', hv⟩ := imag_bounds015 q hq r hr hm
  set a : ℝ := min δ δ' with ha_def
  set hp : ℝ := max (max hpole hpole') (1 / 2 : ℝ) with hp_def
  set C₀ : ℝ := max C C' with hC₀_def
  set M₀ : ℝ := max M M' with hM₀_def
  have ha : 0 < a := lt_min hδ0 hδ0'
  have hpole_le : hpole ≤ hp := (le_max_left _ _).trans (le_max_left _ _)
  have hpole'_le : hpole' ≤ hp := (le_max_right _ _).trans (le_max_left _ _)
  have hhalf : (1 / 2 : ℝ) ≤ hp := le_max_right _ _
  have hah : a ≤ hp := (min_le_left _ _).trans (hδp.le.trans hpole_le)
  have hhp1 : hp < 1 := max_lt (max_lt hp1 hp1') (by norm_num)
  have hC₀ : 0 ≤ C₀ := hC.trans (le_max_left _ _)
  have hM₀ : 0 ≤ M₀ := hM.trans (le_max_left _ _)
  -- per-coordinate 015 facts
  have hu' : ∀ j : Fin 24,
      (∀ h ∈ Ioo (0:ℝ) δ, uMer086 q r h j = 0 ∧ du086 q r h j = 0) ∧
      (∀ h ∈ Ico hpole 1, |uMer086 q r h j| ≤ M) ∧
      (∀ h ∈ Ico hpole 1, sq096 h * |du086 q r h j| ≤ C) := by
    intro j; have h := hu j; dsimp only at h; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hv' : ∀ j : Fin 24,
      (∀ h ∈ Ioo (0:ℝ) δ', vMer086 q r h j = 0 ∧ dv086 q r h j = 0) ∧
      (∀ h ∈ Ico hpole' 1, |vMer086 q r h j| ≤ M') ∧
      (∀ h ∈ Ico hpole' 1, sq096 h * |dv086 q r h j| ≤ C') := by
    intro j; have h := hv j; dsimp only at h; exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  refine piece_integrable_pole029 (K := 576 * (40 * C₀ * M₀ + 184 * M₀ ^ 2)) ha hah hhp1 ?_
    (derivJ_continuousOn029 q hq r hr hm) ?_
  · -- collar
    intro x hx
    have hx1 : x < 1 := lt_of_lt_of_le hx.2 (hah.trans hhp1.le)
    rw [derivJ_formula029 q hq r hx.1 hx1]
    have hxδ : x ∈ Ioo (0:ℝ) δ := ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
    have hxδ' : x ∈ Ioo (0:ℝ) δ' := ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
    rw [Qf_zero_left029 (fun i => ((hu' i).1 x hxδ).2), Qf_zero_left029 (fun i => ((hv' i).1 x hxδ').2),
      Qf_zero_left029 (fun i => ((hu' i).1 x hxδ).1), Qf_zero_left029 (fun i => ((hv' i).1 x hxδ').1)]
    ring
  · -- pole region
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
    have hs : 0 < sq096 x := sq096_pos029 hx0.le hx.2
    have hxu : x ∈ Ico hpole 1 := ⟨hpole_le.trans hx.1, hx.2⟩
    have hxv : x ∈ Ico hpole' 1 := ⟨hpole'_le.trans hx.1, hx.2⟩
    have hU : ∀ j, |uMer086 q r x j| ≤ M₀ := fun j => ((hu' j).2.1 x hxu).trans (le_max_left _ _)
    have hV : ∀ j, |vMer086 q r x j| ≤ M₀ := fun j => ((hv' j).2.1 x hxv).trans (le_max_right _ _)
    have hdU : ∀ j, |du086 q r x j| ≤ C₀ / sq096 x := fun j =>
      (le_div_iff₀ hs).2 (by rw [mul_comm]; exact ((hu' j).2.2 x hxu).trans (le_max_left _ _))
    have hdV : ∀ j, |dv086 q r x j| ≤ C₀ / sq096 x := fun j =>
      (le_div_iff₀ hs).2 (by rw [mul_comm]; exact ((hv' j).2.2 x hxv).trans (le_max_right _ _))
    have hB : ∀ i j, |B096 x i j| ≤ 10 := fun i j =>
      poleCoefficients020.B_bound (hhalf.trans hx.1) hx.2 i j
    have hBp : ∀ i j, |Bp009 x i j| ≤ 92 / sq096 x := fun i j =>
      (le_div_iff₀ hs).2 (by rw [mul_comm]; exact poleCoefficients020.Bp_bound (hhalf.trans hx.1) hx.2 i j)
    have hCs : 0 ≤ C₀ / sq096 x := div_nonneg hC₀ hs.le
    have h92 : 0 ≤ 92 / sq096 x := div_nonneg (by norm_num) hs.le
    have b1 := Qf_abs_le029 hdU hB hU hCs (by norm_num) hM₀
    have b2 := Qf_abs_le029 hdV hB hV hCs (by norm_num) hM₀
    have b3 := Qf_abs_le029 hU hBp hU hM₀ h92 hM₀
    have b4 := Qf_abs_le029 hV hBp hV hM₀ h92 hM₀
    rw [derivJ_formula029 q hq r hx0 hx.2]
    have hK : 576 * (40 * C₀ * M₀ + 184 * M₀ ^ 2) / sq096 x
        = 2 * (576 * (C₀ / sq096 x * 10 * M₀)) + 2 * (576 * (C₀ / sq096 x * 10 * M₀))
          + 576 * (M₀ * (92 / sq096 x) * M₀) + 576 * (M₀ * (92 / sq096 x) * M₀) := by
      field_simp; ring
    rw [hK]
    have := abs_le.1 b1; have := abs_le.1 b2; have := abs_le.1 b3; have := abs_le.1 b4
    rw [abs_le]; constructor <;> linarith

/-! ### 5. Consumer projection (delivered children) -/

/-- **Delivered Z0-PASS-DER-INT-Lean children**: `D010` and the literal `deriv (current009 0 q r)`
are separately integrable on `Ioo 0 1`, under only the original field/core/radius/mode hypotheses.
The 28 weighted-Gram block clauses of the card are NOT supplied here (partial delivery). -/
theorem der_int_children029 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    IntegrableOn (fun h : ℝ => D010 q r h) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h : ℝ => deriv (fun t : ℝ => current009 0 q r t) h) (Ioo (0:ℝ) 1) volume :=
  ⟨D010_integrable029 q hq r hr hm, derivJ_integrable029 q hq r hr hm⟩

end KWDerInt029
