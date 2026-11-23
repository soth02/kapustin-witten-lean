import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
-- Added (not part of the frozen skeleton; statement unchanged): Fubini on products,
-- `MeasureTheory.integral_integral_swap`, is not in the import closure of the two lines above.
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Input2WeightedEnergy525

/-- Weighted triangular Fubini on `Ioc s t` (local generalisation of the accepted
linear-weight pattern `Input2OrdinaryPrimitiveProduct152.triangular_fubini`):
for integrable `w` and `k`, `∫_{(s,t]} w x (∫_{(s,x]} k) dx = ∫_{(s,t]} (∫_{[y,t]} w) k y dy`. -/
theorem weighted_triangular_fubini (s t : ℝ) (w k : ℝ → ℝ)
    (hw : IntegrableOn w (Set.Ioc s t)) (hk : IntegrableOn k (Set.Ioc s t)) :
    ∫ x in Set.Ioc s t, w x * (∫ y in Set.Ioc s x, k y)
      = ∫ y in Set.Ioc s t, (∫ x in Set.Icc y t, w x) * k y := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc s t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  set μ : Measure ℝ := volume.restrict (Set.Ioc s t) with hμ
  let F : ℝ → ℝ → ℝ := fun x y => if y ≤ x then w x * k y else 0
  have hF_eq : Function.uncurry F =
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ => w p.1 * k p.2) := by
    funext p
    simp [F, Function.uncurry, Set.indicator_apply]
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    rw [hF_eq]
    exact (hw.mul_prod hk).indicator (measurableSet_le measurable_snd measurable_fst)
  have hswap := integral_integral_swap hF_int
  have hL : ∫ x, (∫ y, F x y ∂μ) ∂μ
      = ∫ x in Set.Ioc s t, w x * (∫ y in Set.Ioc s x, k y) := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro x hx
    have h1 : (fun y => F x y) = (Set.Iic x).indicator (fun y => w x * k y) := by
      funext y
      simp [F, Set.indicator_apply]
    show ∫ y in Set.Ioc s t, F x y = w x * ∫ y in Set.Ioc s x, k y
    rw [h1, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic,
      min_eq_right hx.2, integral_const_mul]
  have hR : ∫ y, (∫ x, F x y ∂μ) ∂μ
      = ∫ y in Set.Ioc s t, (∫ x in Set.Icc y t, w x) * k y := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro y hy
    have h1 : (fun x => F x y) = (Set.Ici y).indicator (fun x => w x * k y) := by
      funext x
      simp [F, Set.indicator_apply]
    have h2 : Set.Ioc s t ∩ Set.Ici y = Set.Icc y t := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, hxt⟩, hyx⟩
        exact ⟨hyx, hxt⟩
      · rintro ⟨hyx, hxt⟩
        exact ⟨⟨lt_of_lt_of_le hy.1 hyx, hxt⟩, hyx⟩
    show ∫ x in Set.Ioc s t, F x y = (∫ x in Set.Icc y t, w x) * k y
    rw [h1, setIntegral_indicator measurableSet_Ici, h2, integral_mul_const]
  rw [← hL, hswap, hR]

theorem weighted_of_unweighted (ρ : ℝ) (q f ω ω' : ℝ → ℝ) (G : Set ℝ)
    (hG : G ⊆ Set.Ioo 0 ρ) (hGfull : volume (Set.Ioo 0 ρ \ G) = 0)
    (hf : ∀ a c : ℝ, 0 < a → a < c → c < ρ → IntegrableOn f (Set.Ioo a c))
    (hω : ∀ t ∈ Set.Ioo 0 ρ, HasDerivAt ω (ω' t) t)
    (hω' : ContinuousOn ω' (Set.Ioo 0 ρ))
    (hunw : ∀ a ∈ G, ∀ c ∈ G, a < c → q c - q a = ∫ R in a..c, f R) :
    ∀ a ∈ G, ∀ c ∈ G, a < c →
      ω c * q c - ω a * q a = ∫ R in a..c, (ω R * f R + ω' R * q R) := by
  intro a ha c hc hac
  have ha0 : 0 < a := (hG ha).1
  have hcρ : c < ρ := (hG hc).2
  have hsub : Set.Icc a c ⊆ Set.Ioo 0 ρ := fun x hx =>
    ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt hx.2 hcρ⟩
  have hfIoo : IntegrableOn f (Set.Ioo a c) := hf a c ha0 hac hcρ
  have hfIcc : IntegrableOn f (Set.Icc a c) := integrableOn_Icc_iff_integrableOn_Ioo.mpr hfIoo
  have hfIoc : IntegrableOn f (Set.Ioc a c) := integrableOn_Ioc_iff_integrableOn_Ioo.mpr hfIoo
  have hωc : ContinuousOn ω (Set.Icc a c) := fun x hx =>
    (hω x (hsub hx)).continuousAt.continuousWithinAt
  have hω'c : ContinuousOn ω' (Set.Icc a c) := hω'.mono hsub
  -- the absolutely continuous primitive `q a + ∫_{(a,x]} f`
  have hPc : ContinuousOn (fun x => ∫ y in Set.Ioc a x, f y) (Set.Icc a c) :=
    intervalIntegral.continuousOn_primitive hfIcc
  -- it agrees with `q` at every good radius above `a` (actual values, not a.e.)
  have hqG : ∀ y ∈ G, a < y → q y = q a + ∫ x in Set.Ioc a y, f x := by
    intro y hy hay
    have h := hunw a ha y hy hay
    rw [intervalIntegral.integral_of_le hay.le] at h
    linarith
  -- hence almost everywhere on `(a,c]`, since `G` has full measure in `(0,ρ)`
  have hq_ae : ∀ᵐ y ∂(volume.restrict (Set.Ioc a c)),
      ω' y * q y = ω' y * (q a + ∫ x in Set.Ioc a y, f x) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_zero_iff_ae_nmem.mp hGfull] with y hy hyI
    have hyG : y ∈ G := by
      by_contra hn
      exact hy ⟨hsub (Set.Ioc_subset_Icc_self hyI), hn⟩
    rw [hqG y hyG hyI.1]
  -- integrability on `(a,c]`
  have hωf : IntegrableOn (fun R => ω R * f R) (Set.Ioc a c) :=
    (hfIcc.continuousOn_mul hωc isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hω'I : IntegrableOn ω' (Set.Ioc a c) :=
    hω'c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hω'P : IntegrableOn (fun R => ω' R * ∫ x in Set.Ioc a R, f x) (Set.Ioc a c) :=
    (hω'c.mul hPc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hconst : IntegrableOn (fun R => q a * ω' R) (Set.Ioc a c) := hω'I.const_mul (q a)
  have hsum : IntegrableOn
      (fun R => q a * ω' R + ω' R * ∫ x in Set.Ioc a R, f x) (Set.Ioc a c) :=
    hconst.add hω'P
  -- FTC for the C¹ weight
  have hFTC : ∀ y ∈ Set.Icc a c, ∫ x in Set.Icc y c, ω' x = ω c - ω y := by
    intro y hy
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.2]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [Set.uIcc_of_le hy.2] at hx
      exact hω x (hsub ⟨le_trans hy.1 hx.1, hx.2⟩)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hy.2]
      exact hω'c.mono (Set.Icc_subset_Icc hy.1 le_rfl)
  have hω'int : ∫ x in Set.Ioc a c, ω' x = ω c - ω a := by
    rw [← integral_Icc_eq_integral_Ioc]
    exact hFTC a ⟨le_rfl, hac.le⟩
  -- triangular Fubini with the weight `ω'`
  have hfub : ∫ x in Set.Ioc a c, ω' x * (∫ y in Set.Ioc a x, f y)
      = ∫ y in Set.Ioc a c, (ω c - ω y) * f y := by
    refine (weighted_triangular_fubini a c ω' f hω'I hfIoc).trans ?_
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro y hy
    show (∫ x in Set.Icc y c, ω' x) * f y = (ω c - ω y) * f y
    rw [hFTC y (Set.Ioc_subset_Icc_self hy)]
  have hsplit : ∫ y in Set.Ioc a c, (ω c - ω y) * f y
      = ω c * (∫ y in Set.Ioc a c, f y) - ∫ y in Set.Ioc a c, ω y * f y := by
    have h : (fun y => (ω c - ω y) * f y) = fun y => ω c * f y - ω y * f y := by
      funext y; ring
    rw [h, integral_sub (hfIoc.const_mul (ω c)) hωf, integral_const_mul]
  have hqc : q c = q a + ∫ y in Set.Ioc a c, f y := hqG c hc hac
  have hstep : ∫ R in Set.Ioc a c, (ω R * f R + ω' R * q R)
      = ∫ R in Set.Ioc a c,
          (ω R * f R + (q a * ω' R + ω' R * ∫ x in Set.Ioc a R, f x)) := by
    refine integral_congr_ae ?_
    filter_upwards [hq_ae] with y hy
    rw [hy]
    ring
  rw [intervalIntegral.integral_of_le hac.le, hstep, integral_add hωf hsum,
    integral_add hconst hω'P, integral_const_mul, hω'int, hfub, hsplit, hqc]
  ring

end Input2WeightedEnergy525
