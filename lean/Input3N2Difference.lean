import Input3N2ChangeVariables
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell
open Input3NearVolume (profile bandPower)
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
namespace Input3N2

private theorem scaled_change (j : Fin 3) (t : ℝ) (p q : Point) (hp : 0 < p 3) :
    |rT (move j (-t) p) q/p 3 - rT p q/p 3| ≤ |t| / p 3 := by
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (by simpa only [abs_neg] using radius_change j (-t) p q) hp.le

/-- All height clips pass through unchanged. Translating the hard inner shell transfers its signed
difference onto two value-row boundary bands whose four-dimensional mass is O(|t|/y). -/
theorem translation_bound {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : 0 < p 3) (j : Fin 3) {C : Set ℝ} (hC : MeasurableSet C)
    (a b t : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/128) (ht : |t|/p 3 ≤ a/2) :
    ‖(∫ q in region p a b C, physical 0 (move j t p) q ∂sourceMeasure) -
      ∫ q in region p a b C, physical 0 p q ∂sourceMeasure‖ ≤ 128*A*(|t|/p 3) := by
  let δ := |t|/p 3
  let D := region p a b C
  let D' := region (move j (-t) p) a b C
  let f := near ζ 0 p
  have hδ : 0 ≤ δ := div_nonneg (abs_nonneg _) hp.le
  have ht' : δ ≤ a/2 := ht
  have hcap : b+δ ≤ 1/64 := by linarith
  have hm : MeasurableSet D := region_meas _ _ _ hC
  have hm' : MeasurableSet D' := region_meas _ _ _ hC
  have hc (q : Point) := scaled_change j t p q hp
  have hD (q : Point) (hq : q ∈ D) : rT p q / p 3 ∈ Ioc (a-δ) (b+δ) := by
    have h : rT p q / p 3 ∈ Ioc a b := hq.1
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hD' (q : Point) (hq : q ∈ D') : rT p q / p 3 ∈ Ioc (a-δ) (b+δ) := by
    have h : rT (move j (-t) p) q / (move j (-t) p) 3 ∈ Ioc a b := hq.1
    rw [move_height] at h
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hc q)
    change -δ ≤ _ at h₁; change _ ≤ δ at h₂
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have H (S : Set Point) (hmS : MeasurableSet S) (hs : ∀ q ∈ S, rT p q / p 3 ∈ Ioc (a-δ) (b+δ)) :
      Integrable (S.indicator f) sourceMeasure ∧
      (∫ q in S, physical 0 p q ∂sourceMeasure) = ∫ q, S.indicator f q ∂sourceMeasure := by
    have hi := (value_absolute hζ hA p hp S hmS (by linarith : 0 ≤ a-δ) (by linarith : a-δ ≤ b+δ)
      (by linarith) (fun q hq _ => hs q hq)).1
    refine ⟨hi.integrable_indicator hmS,?_⟩
    rw [integral_indicator hmS]
    exact setIntegral_congr_fun hmS fun q hq => (near_one hζ 0 p q ((hs q hq).2.trans hcap)).symm
  obtain ⟨hi,hv⟩ := H D hm hD
  obtain ⟨hi',hv'⟩ := H D' hm' hD'
  rw [translate_integral _ _ _ _ _ _ hC]
  change ‖(∫ q in D', physical 0 p q ∂sourceMeasure) - ∫ q in D, physical 0 p q ∂sourceMeasure‖ ≤ _
  rw [hv',hv,← integral_sub hi' hi]
  let W (u : ℝ) := profile p (bandPower (u-δ) (u+δ) (-3))
  have hw (u : ℝ) (h₁ : a ≤ u) (h₂ : u ≤ b) := value_weight p hp (by linarith : 0 ≤ u-δ) (by linarith : u-δ ≤ u+δ) (by linarith : u+δ ≤ 3/64)
  obtain ⟨hia,hva⟩ := hw a le_rfl hab
  obtain ⟨hib,hvb⟩ := hw b hab le_rfl
  have hwn (u : ℝ) (h : a ≤ u) (q : Point) : 0 ≤ A*W u q := mul_nonneg hA.1 (profile_nonneg p hp _ _ _ (by linarith) q)
  have hband (q : Point) (u : ℝ) (hq : rT p q/p 3 ∈ Ioc (u-δ) (u+δ)) : ‖f q‖ ≤ A*W u q := by
    have h := shell_dom hA 0 p hp (u-δ) (u+δ) q
    rw [indicator_of_mem (show q ∈ shell p (u-δ) (u+δ) from hq)] at h
    simpa [f,W,nu] using h
  have hbound (q : Point) (h : ¬ (q ∈ D ↔ q ∈ D')) : ‖f q‖ ≤ A*W a q + A*W b q := by
    have hh : ¬ (rT p q/p 3 ∈ Ioc a b ↔ rT (move j (-t) p) q/p 3 ∈ Ioc a b) := by
      intro H; apply h
      change (_ ∧ q 3 ∈ C) ↔ (_ ∧ q 3 ∈ C)
      unfold shell
      simp only [mem_preimage,move_height,H]
    rcases boundary_bands (hc q) hh with h₁|h₂
    · exact (hband q a h₁).trans (le_add_of_nonneg_right (hwn b hab q))
    · exact (hband q b h₂).trans (le_add_of_nonneg_left (hwn a le_rfl q))
  have hle (q : Point) : ‖D'.indicator f q - D.indicator f q‖ ≤ A*W a q + A*W b q := by
    by_cases hq : q ∈ D <;> by_cases hq' : q ∈ D'
    · simp [hq,hq',add_nonneg (hwn a le_rfl q) (hwn b hab q)]
    · simpa only [indicator_of_mem hq,indicator_of_not_mem hq',zero_sub,norm_neg] using hbound q (fun h => hq' (h.mp hq))
    · simpa only [indicator_of_mem hq',indicator_of_not_mem hq,sub_zero] using hbound q (fun h => hq (h.mpr hq'))
    · simp [hq,hq',add_nonneg (hwn a le_rfl q) (hwn b hab q)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hi'.sub hi).norm ((hia.const_mul A).add (hib.const_mul A)) hle).trans ?_)
  change (∫ q, A*W a q + A*W b q ∂sourceMeasure) ≤ _
  change Integrable (W a) sourceMeasure at hia
  change Integrable (W b) sourceMeasure at hib
  rw [integral_add (hia.const_mul A) (hib.const_mul A),integral_const_mul,integral_const_mul]
  change A*(∫ q, W a q ∂sourceMeasure) + A*(∫ q, W b q ∂sourceMeasure) ≤ 128*A*δ
  change (∫ q, W a q ∂sourceMeasure) ≤ _ at hva
  change (∫ q, W b q ∂sourceMeasure) ≤ _ at hvb
  nlinarith [mul_le_mul_of_nonneg_left hva hA.1,mul_le_mul_of_nonneg_left hvb hA.1]

end Input3N2
