import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false

open MeasureTheory

namespace Input2InverseMassBound518

/-- On `Ioo a b` with `0 < a`, `e R / R` is integrable when `e` is integrable on `Ioo 0 b`
(the factor `R⁻¹` is bounded by `a⁻¹` there). -/
theorem integrableOn_div_Ioo (a b : ℝ) (ha : 0 < a) (e : ℝ → ℝ)
    (heint : IntegrableOn e (Set.Ioo 0 b)) :
    IntegrableOn (fun R => e R / R) (Set.Ioo a b) := by
  have he' : IntegrableOn e (Set.Ioo a b) :=
    heint.mono_set (Set.Ioo_subset_Ioo_left ha.le)
  have hmeas : AEStronglyMeasurable (fun R : ℝ => R⁻¹) (volume.restrict (Set.Ioo a b)) :=
    (measurable_id.inv).aestronglyMeasurable
  have hbound : ∀ᵐ R ∂(volume.restrict (Set.Ioo a b)), ‖(fun R : ℝ => R⁻¹) R‖ ≤ a⁻¹ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro R hR
    have hR0 : 0 < R := ha.trans hR.1
    show ‖R⁻¹‖ ≤ a⁻¹
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR0)]
    exact inv_anti₀ ha hR.1.le
  refine (Integrable.bdd_mul' he' hmeas hbound).congr (Filter.Eventually.of_forall fun R => ?_)
  show R⁻¹ * e R = e R / R
  rw [div_eq_inv_mul]

/-- The real bound: for `a ∈ G ∩ Ioo 0 b`, `∫_{(a,b)} e/R ≤ (2 ∫_{(0,b)} h + |e b|) / p`. -/
theorem setIntegral_div_le
    (b p : ℝ) (hp : 0 < p)
    (e h q : ℝ → ℝ) (G : Set ℝ) (hbG : b ∈ G)
    (hh0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ h R)
    (hhint : IntegrableOn h (Set.Ioo 0 b))
    (hqe : ∀ R ∈ G, -e R ≤ q R)
    (hNB : ∀ a ∈ G, 0 < a → a ≤ b → q a ≤ ∫ R in Set.Ioo 0 a, h R)
    (hW1 : ∀ a ∈ G, ∀ c ∈ G, 0 < a → a < c → c ≤ b →
      q c + p * ∫ R in a..c, e R / R ≤ q a + ∫ R in a..c, h R)
    (a : ℝ) (haG : a ∈ G) (ha0 : 0 < a) (hab : a < b) :
    ∫ R in Set.Ioo a b, e R / R ≤ (2 * (∫ R in Set.Ioo 0 b, h R) + |e b|) / p := by
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 b := Set.Ioo_subset_Ioo_left ha0.le
  have hsub' : Set.Ioo 0 a ⊆ Set.Ioo 0 b := Set.Ioo_subset_Ioo_right hab.le
  have hhnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 b)] h :=
    ae_restrict_of_forall_mem measurableSet_Ioo hh0
  have hEq_e : ∫ R in a..b, e R / R = ∫ R in Set.Ioo a b, e R / R := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hEq_h : ∫ R in a..b, h R = ∫ R in Set.Ioo a b, h R := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have h4 : ∫ R in Set.Ioo 0 a, h R ≤ ∫ R in Set.Ioo 0 b, h R :=
    setIntegral_mono_set hhint hhnn hsub'.eventuallyLE
  have h5 : ∫ R in Set.Ioo a b, h R ≤ ∫ R in Set.Ioo 0 b, h R :=
    setIntegral_mono_set hhint hhnn hsub.eventuallyLE
  have h1 := hW1 a haG b hbG ha0 hab le_rfl
  have h2 := hNB a haG ha0 hab.le
  have h3 := hqe b hbG
  have h6 : e b ≤ |e b| := le_abs_self (e b)
  rw [hEq_e, hEq_h] at h1
  have hkey : p * (∫ R in Set.Ioo a b, e R / R) ≤
      2 * (∫ R in Set.Ioo 0 b, h R) + |e b| := by linarith
  rw [le_div_iff₀ hp]
  linarith [mul_comm (∫ R in Set.Ioo a b, e R / R) p]

/-- The lintegral bound on `Ioo a b` for `a ∈ G ∩ Ioo 0 b`. -/
theorem lintegral_div_le
    (b p : ℝ) (hp : 0 < p)
    (e h q : ℝ → ℝ) (G : Set ℝ) (hbG : b ∈ G)
    (he0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ e R)
    (heint : IntegrableOn e (Set.Ioo 0 b))
    (hh0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ h R)
    (hhint : IntegrableOn h (Set.Ioo 0 b))
    (hqe : ∀ R ∈ G, -e R ≤ q R)
    (hNB : ∀ a ∈ G, 0 < a → a ≤ b → q a ≤ ∫ R in Set.Ioo 0 a, h R)
    (hW1 : ∀ a ∈ G, ∀ c ∈ G, 0 < a → a < c → c ≤ b →
      q c + p * ∫ R in a..c, e R / R ≤ q a + ∫ R in a..c, h R)
    (a : ℝ) (haG : a ∈ G) (ha0 : 0 < a) (hab : a < b) :
    ∫⁻ R in Set.Ioo a b, ENNReal.ofReal (e R / R) ≤
      ENNReal.ofReal ((2 * (∫ R in Set.Ioo 0 b, h R) + |e b|) / p) := by
  have hint := integrableOn_div_Ioo a b ha0 e heint
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo a b)] fun R => e R / R :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun R hR =>
      div_nonneg (he0 R ⟨ha0.trans hR.1, hR.2⟩) (ha0.trans hR.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_le_ofReal
    (setIntegral_div_le b p hp e h q G hbG hh0 hhint hqe hNB hW1 a haG ha0 hab)

/-- `G` meets every `Ioo 0 ε` with `0 < ε ≤ b`, since `Ioo 0 b \ G` is null. -/
theorem exists_mem_Ioo_of_null_compl (b : ℝ) (G : Set ℝ)
    (hG : volume (Set.Ioo 0 b \ G) = 0) (ε : ℝ) (hε : 0 < ε) (hεb : ε ≤ b) :
    ∃ a ∈ G, 0 < a ∧ a < ε := by
  by_contra hcon
  push_neg at hcon
  have hsub : Set.Ioo 0 ε ⊆ Set.Ioo 0 b \ G := by
    intro x hx
    refine ⟨⟨hx.1, hx.2.trans_le hεb⟩, fun hxG => ?_⟩
    exact absurd (hcon x hxG hx.1) (not_le.mpr hx.2)
  have hnull : volume (Set.Ioo 0 ε) = 0 := measure_mono_null hsub hG
  rw [Real.volume_Ioo, sub_zero] at hnull
  linarith [ENNReal.ofReal_eq_zero.mp hnull]

/-- `Ioo 0 b` is the increasing union of `Ioo (b / (n + 2)) b`. -/
theorem Ioo_eq_iUnion (b : ℝ) (hb : 0 < b) :
    Set.Ioo 0 b = ⋃ n : ℕ, Set.Ioo (b / ((n : ℝ) + 2)) b := by
  ext x
  simp only [Set.mem_Ioo, Set.mem_iUnion]
  constructor
  · rintro ⟨hx0, hxb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (b / x)
    refine ⟨n, ?_, hxb⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hpos]
    have hbn : b < n * x := by rwa [div_lt_iff₀ hx0] at hn
    nlinarith
  · rintro ⟨n, hn1, hn2⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨lt_trans (div_pos hb hpos) hn1, hn2⟩

theorem directed_Ioo (b : ℝ) (hb : 0 < b) :
    Directed (· ⊆ ·) (fun n : ℕ => Set.Ioo (b / ((n : ℝ) + 2)) b) := by
  refine Monotone.directed_le ?_
  intro m n hmn
  apply Set.Ioo_subset_Ioo_left
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hmn' : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  exact div_le_div_of_nonneg_left hb.le hm hmn'

theorem inverse_mass_of_comparison
    (b p : ℝ) (hb : 0 < b) (hp : 0 < p)
    (e h q : ℝ → ℝ) (G : Set ℝ)
    (hG : volume (Set.Ioo 0 b \ G) = 0) (hbG : b ∈ G)
    (he0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ e R)
    (heint : IntegrableOn e (Set.Ioo 0 b))
    (hh0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ h R)
    (hhint : IntegrableOn h (Set.Ioo 0 b))
    (hqe : ∀ R ∈ G, -e R ≤ q R)
    (hNB : ∀ a ∈ G, 0 < a → a ≤ b → q a ≤ ∫ R in Set.Ioo 0 a, h R)
    (hW1 : ∀ a ∈ G, ∀ c ∈ G, 0 < a → a < c → c ≤ b →
      q c + p * ∫ R in a..c, e R / R ≤ q a + ∫ R in a..c, h R) :
    ∫⁻ R in Set.Ioo 0 b, ENNReal.ofReal (e R / R) < ⊤ := by
  have hn : ∀ n : ℕ, ∫⁻ R in Set.Ioo (b / ((n : ℝ) + 2)) b, ENNReal.ofReal (e R / R) ≤
      ENNReal.ofReal ((2 * (∫ R in Set.Ioo 0 b, h R) + |e b|) / p) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hε : 0 < b / ((n : ℝ) + 2) := div_pos hb hpos
    have hεb : b / ((n : ℝ) + 2) ≤ b := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      exact div_le_self hb.le h1
    obtain ⟨a, haG, ha0, haε⟩ := exists_mem_Ioo_of_null_compl b G hG _ hε hεb
    have hab : a < b := haε.trans_le hεb
    calc ∫⁻ R in Set.Ioo (b / ((n : ℝ) + 2)) b, ENNReal.ofReal (e R / R)
        ≤ ∫⁻ R in Set.Ioo a b, ENNReal.ofReal (e R / R) :=
          lintegral_mono_set (Set.Ioo_subset_Ioo_left haε.le)
      _ ≤ ENNReal.ofReal ((2 * (∫ R in Set.Ioo 0 b, h R) + |e b|) / p) :=
          lintegral_div_le b p hp e h q G hbG he0 heint hh0 hhint hqe hNB hW1 a haG ha0 hab
  rw [Ioo_eq_iUnion b hb, setLIntegral_iUnion_of_directed _ (directed_Ioo b hb)]
  exact lt_of_le_of_lt (iSup_le hn) ENNReal.ofReal_lt_top

end Input2InverseMassBound518
