/-
Branch zero-picone-selectors-029, owned primary module (Z0-E-PICONE-SEL-Lean).

Constant-two Picone identity, both beta endpoint limits, the three Ioo01-volume
integrabilities and the derivative transport for the FOUR actual halved selectors

  sigmaT (h)  = KWBasis016.sel_t2  (w h) = (w h 17 - w h 19)/2
  sigmaT'(h)  = KWBasis016.sel_tp2 (w h) = (w h 16 + w h 20)/2,   w = uMer086 q r / vMer086 q r,

under ONLY the original `q, hq, r, hr, hm`.  Every analytic premise comes from the
accepted bounds theorem `KWBounds015.actual_zero_profile_bounds015` (its common value
bound M bounds each half and hence the half-sum/difference; its weighted derivative
bound C likewise), then `KWThree015.generic_three015` (integrabilities) and
`KWPicone014.bounded_pole_package014` (identity + limits), exactly as the accepted
`ActualPicone016` did for single coordinates.  The generic step is `combo_package029`.

Nothing here redefines the meridian fields, the selectors, the measure, E085 or the
core predicate; no pole-zero value, decay, sign or energy claim appears.
-/
import BoundsConsumer015
import BoundedPicone014
import Basis016
import ActualPicone016

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWPiconeSel029

open Set
open MeasureTheory
open KWInteger084

/-- Generic step: a half-combination `σ = (a F + b G)/2` with `|a|,|b| ≤ 1` of two
profiles in the common bounded-pole class inherits the class with the SAME `δ, hpole,
C, M`, and hence the three integrabilities, the constant-two Picone identity and both
beta limits.  Clause 2 is the derivative transport on the open interval. -/
theorem combo_package029 (F G σ : ℝ → ℝ) (a b δ hpole C M : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hσ : ∀ h, σ h = (a * F h + b * G h) / 2)
    (hδ0 : 0 < δ) (hδp : δ < hpole) (hp1 : hpole < 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (0:ℝ) 1))
    (hFcol : ∀ h ∈ Ioo (0:ℝ) δ, F h = 0 ∧ deriv F h = 0)
    (hFB : ∀ h ∈ Ico hpole (1:ℝ), |F h| ≤ M)
    (hFW : ∀ h ∈ Ico hpole (1:ℝ), Real.sqrt (1 - h ^ 2) * |deriv F h| ≤ C)
    (hGc : ContDiffOn ℝ (⊤ : ℕ∞) G (Ioo (0:ℝ) 1))
    (hGcol : ∀ h ∈ Ioo (0:ℝ) δ, G h = 0 ∧ deriv G h = 0)
    (hGB : ∀ h ∈ Ico hpole (1:ℝ), |G h| ≤ M)
    (hGW : ∀ h ∈ Ico hpole (1:ℝ), Real.sqrt (1 - h ^ 2) * |deriv G h| ≤ C) :
    ContDiffOn ℝ (⊤ : ℕ∞) σ (Ioo (0:ℝ) 1) ∧
    (∀ h ∈ Ioo (0:ℝ) 1, deriv σ h = (a * deriv F h + b * deriv G h) / 2) ∧
    (∀ h ∈ Ioo (0:ℝ) δ, σ h = 0 ∧ deriv σ h = 0) ∧
    (∀ h ∈ Ico hpole (1:ℝ), |σ h| ≤ M) ∧
    (∀ h ∈ Ico hpole (1:ℝ), Real.sqrt (1 - h ^ 2) * |deriv σ h| ≤ C) ∧
    IntegrableOn (fun h => (σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    (((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h) ^ 2)
        = (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2)
          + 2 * ∫ h in Ioo (0:ℝ) 1, (σ h) ^ 2)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 1 (Iio 1)) (nhds 0)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  have hσ' : σ = fun h => (a * F h + b * G h) / 2 := funext hσ
  subst hσ'
  have hp0 : (0:ℝ) < hpole := lt_trans hδ0 hδp
  have hδ1 : δ < 1 := lt_trans hδp hp1
  have hF1 : ContDiffOn ℝ 1 F (Ioo (0:ℝ) 1) := hFc.of_le (by exact_mod_cast le_top)
  have hG1 : ContDiffOn ℝ 1 G (Ioo (0:ℝ) 1) := hGc.of_le (by exact_mod_cast le_top)
  have hFd : ∀ h ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ F h := fun h hh =>
    (hF1.differentiableOn le_rfl).differentiableAt (isOpen_Ioo.mem_nhds hh)
  have hGd : ∀ h ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ G h := fun h hh =>
    (hG1.differentiableOn le_rfl).differentiableAt (isOpen_Ioo.mem_nhds hh)
  -- smoothness of the half-combination
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun h => (a * F h + b * G h) / 2) (Ioo (0:ℝ) 1) :=
    ((contDiffOn_const.mul hFc).add (contDiffOn_const.mul hGc)).div_const 2
  -- derivative transport on the open interval
  have hder : ∀ h ∈ Ioo (0:ℝ) 1,
      deriv (fun h => (a * F h + b * G h) / 2) h = (a * deriv F h + b * deriv G h) / 2 := by
    intro h hh
    exact ((((hFd h hh).hasDerivAt.const_mul a).add
      ((hGd h hh).hasDerivAt.const_mul b)).div_const 2).deriv
  -- zero collar (value and derivative)
  have hcol : ∀ h ∈ Ioo (0:ℝ) δ,
      (fun h => (a * F h + b * G h) / 2) h = 0 ∧
      deriv (fun h => (a * F h + b * G h) / 2) h = 0 := by
    intro h hh
    have hh1 : h ∈ Ioo (0:ℝ) 1 := ⟨hh.1, lt_trans hh.2 hδ1⟩
    obtain ⟨hF0, hF0'⟩ := hFcol h hh
    obtain ⟨hG0, hG0'⟩ := hGcol h hh
    refine ⟨?_, ?_⟩
    · show (a * F h + b * G h) / 2 = 0
      rw [hF0, hG0]; ring
    · rw [hder h hh1, hF0', hG0']; ring
  -- value bound on the pole strip: the SAME M
  have hB : ∀ h ∈ Ico hpole (1:ℝ), |(fun h => (a * F h + b * G h) / 2) h| ≤ M := by
    intro h hh
    have h1 : |a| * |F h| ≤ 1 * M := mul_le_mul ha (hFB h hh) (abs_nonneg _) zero_le_one
    have h2 : |b| * |G h| ≤ 1 * M := mul_le_mul hb (hGB h hh) (abs_nonneg _) zero_le_one
    have h3 := abs_add (a * F h) (b * G h)
    rw [abs_mul, abs_mul] at h3
    show |(a * F h + b * G h) / 2| ≤ M
    rw [abs_div, abs_two]
    linarith
  -- weighted derivative bound on the pole strip: the SAME C
  have hW : ∀ h ∈ Ico hpole (1:ℝ),
      Real.sqrt (1 - h ^ 2) * |deriv (fun h => (a * F h + b * G h) / 2) h| ≤ C := by
    intro h hh
    have hh1 : h ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le hp0 hh.1, hh.2⟩
    rw [hder h hh1]
    have hs0 : 0 ≤ Real.sqrt (1 - h ^ 2) := Real.sqrt_nonneg _
    have e1 : |a| * (Real.sqrt (1 - h ^ 2) * |deriv F h|) ≤ 1 * C :=
      mul_le_mul ha (hFW h hh) (by positivity) zero_le_one
    have e2 : |b| * (Real.sqrt (1 - h ^ 2) * |deriv G h|) ≤ 1 * C :=
      mul_le_mul hb (hGW h hh) (by positivity) zero_le_one
    have h3 := abs_add (a * deriv F h) (b * deriv G h)
    rw [abs_mul, abs_mul] at h3
    rw [abs_div, abs_two]
    have h4 : Real.sqrt (1 - h ^ 2) * (|a * deriv F h + b * deriv G h| / 2)
        ≤ Real.sqrt (1 - h ^ 2) * ((|a| * |deriv F h| + |b| * |deriv G h|) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    linarith
  obtain ⟨hI1, hI2, hI3⟩ :=
    KWThree015.generic_three015 hδ0 hδp hp1 hC hM (hsm.of_le (by exact_mod_cast le_top)) hcol hB hW
  have hFz : ∀ h ∈ Ioo (0:ℝ) δ, (fun h => (a * F h + b * G h) / 2) h = 0 :=
    fun h hh => (hcol h hh).1
  have hFb : ∀ h ∈ Ioo hpole 1, |(fun h => (a * F h + b * G h) / 2) h| ≤ M :=
    fun h hh => hB h (Ioo_subset_Ico_self hh)
  exact ⟨hsm, hder, hcol, hB, hW, hI1, hI2, hI3,
    KWPicone014.bounded_pole_package014 _ δ M hpole hsm hδ0 hδ1 hFz hM hp0 hp1 hFb hI2 hI3 hI1⟩

/-! ## The four actual selector packages

Statement shape (identical for all four): derivative transport on `Ioo 0 1` in the
literal `KWData086.du086`/`dv086` form, the three integrabilities, then the
`bounded_pole_package014` triple (identity, upper limit, lower limit). -/

/-- **Gate package.**  Actual REAL field, selector `sel_t2` (T-block, weight 2). -/
theorem u_t_package029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    let σ := fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)
    (∀ h ∈ Ioo (0:ℝ) 1, deriv σ h = KWBasis016.sel_t2 (KWData086.du086 q r h)) ∧
    IntegrableOn (fun h => (σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    (((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h) ^ 2)
        = (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2)
          + 2 * ∫ h in Ioo (0:ℝ) 1, (σ h) ^ 2)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 1 (Iio 1)) (nhds 0)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  intro σ
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hall⟩ :=
    KWBounds015.actual_zero_profile_bounds015 q hq r hr hm
  obtain ⟨hFc, hFcol, hFB, hFW, -, -, -⟩ := hall (Sum.inl 17)
  obtain ⟨hGc, hGcol, hGB, hGW, -, -, -⟩ := hall (Sum.inl 19)
  have hσ : ∀ h, σ h = (1 * KWBounds015.profile015 q r (Sum.inl 17) h
      + (-1) * KWBounds015.profile015 q r (Sum.inl 19) h) / 2 := by
    intro h
    show (KWData086.uMer086 q r h 17 - KWData086.uMer086 q r h 19) / 2
      = (1 * KWData086.uMer086 q r h 17 + (-1) * KWData086.uMer086 q r h 19) / 2
    ring
  obtain ⟨-, hder, -, -, -, hI1, hI2, hI3, hpk⟩ :=
    combo_package029 _ _ σ 1 (-1) δ hpole C M (by simp) (by simp) hσ hδ0 hδp hp1 hC hM
      hFc hFcol hFB hFW hGc hGcol hGB hGW
  refine ⟨?_, hI1, hI2, hI3, hpk⟩
  intro h hh
  rw [hder h hh]
  show (1 * deriv (fun t => KWData086.uMer086 q r t 17) h
      + (-1) * deriv (fun t => KWData086.uMer086 q r t 19) h) / 2
    = (deriv (fun t => KWData086.uMer086 q r t 17) h
      - deriv (fun t => KWData086.uMer086 q r t 19) h) / 2
  ring

/-- Actual REAL field, selector `sel_tp2` (T'-block, weight 2). -/
theorem u_tp_package029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    let σ := fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)
    (∀ h ∈ Ioo (0:ℝ) 1, deriv σ h = KWBasis016.sel_tp2 (KWData086.du086 q r h)) ∧
    IntegrableOn (fun h => (σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    (((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h) ^ 2)
        = (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2)
          + 2 * ∫ h in Ioo (0:ℝ) 1, (σ h) ^ 2)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 1 (Iio 1)) (nhds 0)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  intro σ
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hall⟩ :=
    KWBounds015.actual_zero_profile_bounds015 q hq r hr hm
  obtain ⟨hFc, hFcol, hFB, hFW, -, -, -⟩ := hall (Sum.inl 16)
  obtain ⟨hGc, hGcol, hGB, hGW, -, -, -⟩ := hall (Sum.inl 20)
  have hσ : ∀ h, σ h = (1 * KWBounds015.profile015 q r (Sum.inl 16) h
      + 1 * KWBounds015.profile015 q r (Sum.inl 20) h) / 2 := by
    intro h
    show (KWData086.uMer086 q r h 16 + KWData086.uMer086 q r h 20) / 2
      = (1 * KWData086.uMer086 q r h 16 + 1 * KWData086.uMer086 q r h 20) / 2
    ring
  obtain ⟨-, hder, -, -, -, hI1, hI2, hI3, hpk⟩ :=
    combo_package029 _ _ σ 1 1 δ hpole C M (by simp) (by simp) hσ hδ0 hδp hp1 hC hM
      hFc hFcol hFB hFW hGc hGcol hGB hGW
  refine ⟨?_, hI1, hI2, hI3, hpk⟩
  intro h hh
  rw [hder h hh]
  show (1 * deriv (fun t => KWData086.uMer086 q r t 16) h
      + 1 * deriv (fun t => KWData086.uMer086 q r t 20) h) / 2
    = (deriv (fun t => KWData086.uMer086 q r t 16) h
      + deriv (fun t => KWData086.uMer086 q r t 20) h) / 2
  ring

/-- Actual IMAGINARY field, selector `sel_t2` (T-block, weight 2). -/
theorem v_t_package029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    let σ := fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)
    (∀ h ∈ Ioo (0:ℝ) 1, deriv σ h = KWBasis016.sel_t2 (KWData086.dv086 q r h)) ∧
    IntegrableOn (fun h => (σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    (((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h) ^ 2)
        = (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2)
          + 2 * ∫ h in Ioo (0:ℝ) 1, (σ h) ^ 2)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 1 (Iio 1)) (nhds 0)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  intro σ
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hall⟩ :=
    KWBounds015.actual_zero_profile_bounds015 q hq r hr hm
  obtain ⟨hFc, hFcol, hFB, hFW, -, -, -⟩ := hall (Sum.inr 17)
  obtain ⟨hGc, hGcol, hGB, hGW, -, -, -⟩ := hall (Sum.inr 19)
  have hσ : ∀ h, σ h = (1 * KWBounds015.profile015 q r (Sum.inr 17) h
      + (-1) * KWBounds015.profile015 q r (Sum.inr 19) h) / 2 := by
    intro h
    show (KWData086.vMer086 q r h 17 - KWData086.vMer086 q r h 19) / 2
      = (1 * KWData086.vMer086 q r h 17 + (-1) * KWData086.vMer086 q r h 19) / 2
    ring
  obtain ⟨-, hder, -, -, -, hI1, hI2, hI3, hpk⟩ :=
    combo_package029 _ _ σ 1 (-1) δ hpole C M (by simp) (by simp) hσ hδ0 hδp hp1 hC hM
      hFc hFcol hFB hFW hGc hGcol hGB hGW
  refine ⟨?_, hI1, hI2, hI3, hpk⟩
  intro h hh
  rw [hder h hh]
  show (1 * deriv (fun t => KWData086.vMer086 q r t 17) h
      + (-1) * deriv (fun t => KWData086.vMer086 q r t 19) h) / 2
    = (deriv (fun t => KWData086.vMer086 q r t 17) h
      - deriv (fun t => KWData086.vMer086 q r t 19) h) / 2
  ring

/-- Actual IMAGINARY field, selector `sel_tp2` (T'-block, weight 2). -/
theorem v_tp_package029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    let σ := fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)
    (∀ h ∈ Ioo (0:ℝ) 1, deriv σ h = KWBasis016.sel_tp2 (KWData086.dv086 q r h)) ∧
    IntegrableOn (fun h => (σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun h => (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2) (Ioo (0:ℝ) 1) volume ∧
    (((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h) ^ 2)
        = (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv σ h - σ h / h) ^ 2)
          + 2 * ∫ h in Ioo (0:ℝ) 1, (σ h) ^ 2)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 1 (Iio 1)) (nhds 0)
      ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (σ h) ^ 2)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  intro σ
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hall⟩ :=
    KWBounds015.actual_zero_profile_bounds015 q hq r hr hm
  obtain ⟨hFc, hFcol, hFB, hFW, -, -, -⟩ := hall (Sum.inr 16)
  obtain ⟨hGc, hGcol, hGB, hGW, -, -, -⟩ := hall (Sum.inr 20)
  have hσ : ∀ h, σ h = (1 * KWBounds015.profile015 q r (Sum.inr 16) h
      + 1 * KWBounds015.profile015 q r (Sum.inr 20) h) / 2 := by
    intro h
    show (KWData086.vMer086 q r h 16 + KWData086.vMer086 q r h 20) / 2
      = (1 * KWData086.vMer086 q r h 16 + 1 * KWData086.vMer086 q r h 20) / 2
    ring
  obtain ⟨-, hder, -, -, -, hI1, hI2, hI3, hpk⟩ :=
    combo_package029 _ _ σ 1 1 δ hpole C M (by simp) (by simp) hσ hδ0 hδp hp1 hC hM
      hFc hFcol hFB hFW hGc hGcol hGB hGW
  refine ⟨?_, hI1, hI2, hI3, hpk⟩
  intro h hh
  rw [hder h hh]
  show (1 * deriv (fun t => KWData086.vMer086 q r t 16) h
      + 1 * deriv (fun t => KWData086.vMer086 q r t 20) h) / 2
    = (deriv (fun t => KWData086.vMer086 q r t 16) h
      + deriv (fun t => KWData086.vMer086 q r t 20) h) / 2
  ring


/-- Doubled consumer, weight 2 on `sel_t2` of `uMer086`: `2∫pσ'² = 2∫p(σ'-σ/h)² + 4∫σ²`. -/
theorem u_t_doubled029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)) h) ^ 2) = 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)) h - (fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)) h / h) ^ 2) + 4 * (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)) h) ^ 2) := by
  obtain ⟨-, -, -, -, e, -, -⟩ := u_t_package029 q hq r hr hm
  linarith

/-- Four-triple consumer, triple `(w3, w9, sel_t2)` of `uMer086` with the ORIGINAL Gram
weights (1,1,2): coordinate Picone from accepted `ActualPicone016`, selector Picone from this
module.  Third contribution `2∫pσ'² = 2∫p(σ'-σ/h)² + 4∫σ²`. -/
theorem u_t_triple029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.uMer086 q r h 3) h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.uMer086 q r h 9) h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)) h) ^ 2)
      = ((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.uMer086 q r h 3) h - (fun h : ℝ => KWData086.uMer086 q r h 3) h / h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.uMer086 q r h 9) h - (fun h : ℝ => KWData086.uMer086 q r h 9) h / h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)) h - (fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)) h / h) ^ 2))
        + 2 * ((∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWData086.uMer086 q r h 3) h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWData086.uMer086 q r h 9) h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWBasis016.sel_t2 (KWData086.uMer086 q r h)) h) ^ 2)) := by
  obtain ⟨e3, -, -⟩ := KWActualPicone016.actual_real_picone016 q hq r hr hm 3
  obtain ⟨e9, -, -⟩ := KWActualPicone016.actual_real_picone016 q hq r hr hm 9
  obtain ⟨-, -, -, -, es, -, -⟩ := u_t_package029 q hq r hr hm
  linarith

/-- Doubled consumer, weight 2 on `sel_tp2` of `uMer086`: `2∫pσ'² = 2∫p(σ'-σ/h)² + 4∫σ²`. -/
theorem u_tp_doubled029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)) h) ^ 2) = 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)) h - (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)) h / h) ^ 2) + 4 * (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)) h) ^ 2) := by
  obtain ⟨-, -, -, -, e, -, -⟩ := u_tp_package029 q hq r hr hm
  linarith

/-- Four-triple consumer, triple `(w6, w12, sel_tp2)` of `uMer086` with the ORIGINAL Gram
weights (1,1,2): coordinate Picone from accepted `ActualPicone016`, selector Picone from this
module.  Third contribution `2∫pσ'² = 2∫p(σ'-σ/h)² + 4∫σ²`. -/
theorem u_tp_triple029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.uMer086 q r h 6) h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.uMer086 q r h 12) h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)) h) ^ 2)
      = ((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.uMer086 q r h 6) h - (fun h : ℝ => KWData086.uMer086 q r h 6) h / h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.uMer086 q r h 12) h - (fun h : ℝ => KWData086.uMer086 q r h 12) h / h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)) h - (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)) h / h) ^ 2))
        + 2 * ((∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWData086.uMer086 q r h 6) h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWData086.uMer086 q r h 12) h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWBasis016.sel_tp2 (KWData086.uMer086 q r h)) h) ^ 2)) := by
  obtain ⟨e3, -, -⟩ := KWActualPicone016.actual_real_picone016 q hq r hr hm 6
  obtain ⟨e9, -, -⟩ := KWActualPicone016.actual_real_picone016 q hq r hr hm 12
  obtain ⟨-, -, -, -, es, -, -⟩ := u_tp_package029 q hq r hr hm
  linarith

/-- Doubled consumer, weight 2 on `sel_t2` of `vMer086`: `2∫pσ'² = 2∫p(σ'-σ/h)² + 4∫σ²`. -/
theorem v_t_doubled029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)) h) ^ 2) = 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)) h - (fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)) h / h) ^ 2) + 4 * (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)) h) ^ 2) := by
  obtain ⟨-, -, -, -, e, -, -⟩ := v_t_package029 q hq r hr hm
  linarith

/-- Four-triple consumer, triple `(w3, w9, sel_t2)` of `vMer086` with the ORIGINAL Gram
weights (1,1,2): coordinate Picone from accepted `ActualPicone016`, selector Picone from this
module.  Third contribution `2∫pσ'² = 2∫p(σ'-σ/h)² + 4∫σ²`. -/
theorem v_t_triple029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.vMer086 q r h 3) h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.vMer086 q r h 9) h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)) h) ^ 2)
      = ((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.vMer086 q r h 3) h - (fun h : ℝ => KWData086.vMer086 q r h 3) h / h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.vMer086 q r h 9) h - (fun h : ℝ => KWData086.vMer086 q r h 9) h / h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)) h - (fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)) h / h) ^ 2))
        + 2 * ((∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWData086.vMer086 q r h 3) h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWData086.vMer086 q r h 9) h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWBasis016.sel_t2 (KWData086.vMer086 q r h)) h) ^ 2)) := by
  obtain ⟨e3, -, -⟩ := KWActualPicone016.actual_imag_picone016 q hq r hr hm 3
  obtain ⟨e9, -, -⟩ := KWActualPicone016.actual_imag_picone016 q hq r hr hm 9
  obtain ⟨-, -, -, -, es, -, -⟩ := v_t_package029 q hq r hr hm
  linarith

/-- Doubled consumer, weight 2 on `sel_tp2` of `vMer086`: `2∫pσ'² = 2∫p(σ'-σ/h)² + 4∫σ²`. -/
theorem v_tp_doubled029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)) h) ^ 2) = 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)) h - (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)) h / h) ^ 2) + 4 * (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)) h) ^ 2) := by
  obtain ⟨-, -, -, -, e, -, -⟩ := v_tp_package029 q hq r hr hm
  linarith

/-- Four-triple consumer, triple `(w6, w12, sel_tp2)` of `vMer086` with the ORIGINAL Gram
weights (1,1,2): coordinate Picone from accepted `ActualPicone016`, selector Picone from this
module.  Third contribution `2∫pσ'² = 2∫p(σ'-σ/h)² + 4∫σ²`. -/
theorem v_tp_triple029
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.vMer086 q r h 6) h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.vMer086 q r h 12) h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)) h) ^ 2)
      = ((∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.vMer086 q r h 6) h - (fun h : ℝ => KWData086.vMer086 q r h 6) h / h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWData086.vMer086 q r h 12) h - (fun h : ℝ => KWData086.vMer086 q r h 12) h / h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)) h - (fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)) h / h) ^ 2))
        + 2 * ((∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWData086.vMer086 q r h 6) h) ^ 2) + (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWData086.vMer086 q r h 12) h) ^ 2) + 2 * (∫ h in Ioo (0:ℝ) 1, ((fun h : ℝ => KWBasis016.sel_tp2 (KWData086.vMer086 q r h)) h) ^ 2)) := by
  obtain ⟨e3, -, -⟩ := KWActualPicone016.actual_imag_picone016 q hq r hr hm 6
  obtain ⟨e9, -, -⟩ := KWActualPicone016.actual_imag_picone016 q hq r hr hm 12
  obtain ⟨-, -, -, -, es, -, -⟩ := v_tp_package029 q hq r hr hm
  linarith

end KWPiconeSel029

#check @KWPiconeSel029.combo_package029
#check @KWPiconeSel029.u_t_package029
#check @KWPiconeSel029.u_tp_package029
#check @KWPiconeSel029.v_t_package029
#check @KWPiconeSel029.v_tp_package029
#check @KWPiconeSel029.u_t_triple029
#check @KWPiconeSel029.v_tp_triple029
#print axioms KWPiconeSel029.combo_package029
#print axioms KWPiconeSel029.u_t_package029
#print axioms KWPiconeSel029.u_tp_package029
#print axioms KWPiconeSel029.v_t_package029
#print axioms KWPiconeSel029.v_tp_package029
#print axioms KWPiconeSel029.u_t_doubled029
#print axioms KWPiconeSel029.u_tp_doubled029
#print axioms KWPiconeSel029.v_t_doubled029
#print axioms KWPiconeSel029.v_tp_doubled029
#print axioms KWPiconeSel029.u_t_triple029
#print axioms KWPiconeSel029.u_tp_triple029
#print axioms KWPiconeSel029.v_t_triple029
#print axioms KWPiconeSel029.v_tp_triple029
