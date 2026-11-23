import Input3N2Difference
import Input3N2Derivative
open MeasureTheory Filter Set Metric KWTargetPerturbation Input3PhysicalKernel Input3Shell
open MWLitSmoothCutoffAdmissibility1197
open scoped Topology
set_option autoImplicit false
namespace Input3N2

private theorem norm_of_translation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : ℝ → X) (V : X) {y A : ℝ} (hy : 0 < y) (hA : 0 ≤ A) (hd : HasDerivAt F (y⁻¹ • V) 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, ‖F t-F 0‖ ≤ 128*A*(|t|/y)) : ‖V‖ ≤ 128*A := by
  have hL := norm_deriv_le_of_lip' (f := F) (x₀ := (0:ℝ)) (C := 128*A/y)
    (div_nonneg (mul_nonneg (by norm_num) hA) hy.le) (h.mono (fun t ht => by
      rw [sub_zero,Real.norm_eq_abs]
      exact ht.trans_eq (by ring)))
  have HV : V = y • (y⁻¹ • V) := (smul_inv_smul₀ hy.ne' V).symm
  calc
    _ = ‖y • (y⁻¹ • V)‖ := congrArg norm HV
    _ ≤ ‖y‖ * ‖y⁻¹ • V‖ := norm_smul_le ..
    _ ≤ y*(128*A/y) := by rw [Real.norm_eq_abs,abs_of_pos hy,← hd.deriv]; exact mul_le_mul_of_nonneg_left hL hy.le
    _ = _ := by field_simp

theorem inner {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : p ∈ KWMW272.Slab) (j : Fin 3) {C : Set ℝ} (hC : MeasurableSet C)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/128) :
    ‖∫ q in region p a b C, near ζ j.castSucc.succ p q ∂sourceMeasure‖ ≤ 128*A := by
  let F (t : ℝ) := ∫ q in region p a b C, physical 0 (move j t p) q ∂sourceMeasure
  let V := ∫ q in region p a b C, physical j.castSucc.succ p q ∂sourceMeasure
  let y := p 3
  have hy : 0 < y := hp.1
  have he : ∀ᶠ t : ℝ in 𝓝 0, |t|/y ≤ a/2 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < a*y/2 by positivity)] with t ht
    apply (div_le_iff₀ hy).mpr
    have hv : |t| < a*y/2 := by simpa only [mem_ball,Real.dist_eq,sub_zero] using ht
    linarith
  have hd : HasDerivAt F (y⁻¹ • V) 0 := derivative_integral hζ hA p hp j hC a b ha hab hb
  have H : ∀ᶠ t : ℝ in 𝓝 0, ‖F t-F 0‖ ≤ 128*A*(|t|/y) := he.mono (fun t ht => by
    have HH := translation_bound hζ hA p hy j hC a b t ha hab hb ht
    change ‖(∫ q in region p a b C, physical 0 (move j t p) q ∂sourceMeasure) -
      ∫ q in region p a b C, physical 0 (move j 0 p) q ∂sourceMeasure‖ ≤ _
    rw [move_zero]; exact HH)
  have hnear : (∫ q in region p a b C, near ζ j.castSucc.succ p q ∂sourceMeasure) = V :=
    setIntegral_congr_fun (region_meas _ _ _ hC) (fun q hq => near_one hζ _ _ _ (by
      have h : rT p q/p 3 ∈ Ioc a b := hq.1
      linarith [h.2]))
  rw [hnear]
  exact norm_of_translation F V hy hA.1 hd H

noncomputable def hard (p : Point) (e : ℝ) (C : Set ℝ) : Set Point :=
  {q | e < rT p q/p 3 ∧ q 3 ∈ C}

theorem hard_meas (p : Point) (e : ℝ) {C : Set ℝ} (hC : MeasurableSet C) : MeasurableSet (hard p e C) :=
  (measurableSet_lt measurable_const ((Input3SourceCutoffs.measurable_radius p).div_const _)).inter
    (hC.preimage (measurable_pi_apply _))

theorem hard_integrable {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : 0 < p 3) (i : Fin 5) (e : ℝ) (he : 0 < e) {C : Set ℝ} (hC : MeasurableSet C) :
    IntegrableOn (near ζ i p) (hard p e C) sourceMeasure := by
  have hl : 0 < min e (1/128) := lt_min he (by norm_num)
  have hb : min e (1/128) < 1/32 := (min_le_right ..).trans_lt (by norm_num)
  have H (q : Point) (hq : q ∈ hard p e C) (hk : near ζ i p q ≠ 0) :
      q ∈ shell p (min e (1/128)) (1/32) := ⟨(min_le_left ..).trans_lt hq.1,(near_support hζ i p q hk).2.le⟩
  by_cases hi : i=0
  · subst i
    exact (value_absolute hζ hA p hp _ (hard_meas _ _ hC) hl.le hb.le (by norm_num) H).1
  · exact (tangent_absolute hζ hA i hi p hp _ (hard_meas _ _ hC) hl hb (by norm_num) H).1

theorem value_hard {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : 0 < p 3) (e : ℝ) (he : 0 < e) {C : Set ℝ} (hC : MeasurableSet C) :
    ‖∫ q in hard p e C, near ζ 0 p q ∂sourceMeasure‖ ≤ A := by
  have hr (q : Point) (hq : q ∈ hard p e C) (hk : near ζ 0 p q ≠ 0) : q ∈ shell p 0 (1/32) :=
    ⟨he.trans hq.1,(near_support hζ _ _ _ hk).2.le⟩
  have H := (value_absolute hζ hA p hp _ (hard_meas _ _ hC) le_rfl (by norm_num : (0:ℝ)≤1/32) (by norm_num) hr).2
  exact (norm_integral_le_integral_norm _).trans (by linarith)

private theorem outer {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : 0 < p 3) (i : Fin 5) (hn : i ≠ 0) (e : ℝ) (he : 1/128 ≤ e)
    {C : Set ℝ} (hC : MeasurableSet C) : ‖∫ q in hard p e C, near ζ i p q ∂sourceMeasure‖ ≤ 96*A := by
  have hr (q : Point) (hq : q ∈ hard p e C) (hk : near ζ i p q ≠ 0) : q ∈ shell p (1/128) (1/32) :=
    ⟨he.trans_lt hq.1,(near_support hζ _ _ _ hk).2.le⟩
  have H := (tangent_absolute hζ hA i hn p hp _ (hard_meas _ _ hC)
    (by norm_num : (0:ℝ)<1/128) (by norm_num : (1/128:ℝ)<1/32) (by norm_num) hr).2
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  norm_num at H hlog
  exact (norm_integral_le_integral_norm _).trans (by nlinarith [mul_le_mul_of_nonneg_right hlog hA.1])

theorem tangent_hard {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : p ∈ KWMW272.Slab) (j : Fin 3) (e : ℝ) (he : 0 < e) {C : Set ℝ} (hC : MeasurableSet C) :
    ‖∫ q in hard p e C, near ζ j.castSucc.succ p q ∂sourceMeasure‖ ≤ 224*A := by
  by_cases hc : 1/128 ≤ e
  · exact (outer hζ hA p hp.1 _ (Fin.succ_ne_zero _) _ hc hC).trans (by linarith [hA.1])
  have hs : e < 1/128 := lt_of_not_ge hc
  have hm : hard p e C = region p e (1/128) C ∪ hard p (1/128) C := by
    ext q
    change (_ ∧ _) ↔ ((_ ∧ _) ∧ _) ∨ (_ ∧ _)
    constructor
    · rintro ⟨h,hq⟩
      by_cases hr : rT p q/p 3 ≤ 1/128
      · exact Or.inl ⟨⟨h,hr⟩,hq⟩
      · exact Or.inr ⟨lt_of_not_ge hr,hq⟩
    · rintro (⟨h,hq⟩|⟨h,hq⟩)
      · exact ⟨h.1,hq⟩
      · exact ⟨hs.trans h,hq⟩
  have hdis : Disjoint (region p e (1/128) C) (hard p (1/128) C) :=
    Set.disjoint_left.mpr (fun q hq hq' => (not_lt.mpr hq.1.2) hq'.1)
  have hi := hard_integrable hζ hA p hp.1 j.castSucc.succ e he hC
  rw [hm] at hi ⊢
  rw [setIntegral_union hdis (hard_meas _ _ hC) (hi.mono_set subset_union_left) (hi.mono_set subset_union_right)]
  refine (norm_add_le _ _).trans ?_
  linarith [inner hζ hA p hp j hC e (1/128) he hs.le le_rfl,
    outer hζ hA p hp.1 j.castSucc.succ (Fin.succ_ne_zero _) (1/128) le_rfl hC]

end Input3N2
