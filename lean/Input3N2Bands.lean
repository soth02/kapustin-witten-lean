import Input3N2Size
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell
open Input3NearVolume (profile bandPower)
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
namespace Input3N2

noncomputable def region (p : Point) (a b : ℝ) (C : Set ℝ) : Set Point :=
  shell p a b ∩ (fun q : Point => q 3) ⁻¹' C

theorem region_meas (p : Point) (a b : ℝ) {C : Set ℝ} (hC : MeasurableSet C) :
    MeasurableSet (region p a b C) := (measurable_shell p a b).inter (hC.preimage (measurable_pi_apply _))

theorem profile_nonneg (p : Point) (hy : 0 < p 3) (a b e : ℝ) (ha : 0 ≤ a) (q : Point) :
    0 ≤ profile p (bandPower a b e) q :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hy.le _))
    (indicator_nonneg (fun _ h => Real.rpow_nonneg (ha.trans h.1.le) _) _)

theorem near_one {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) (p q : Point)
    (h : rT p q / p 3 ≤ 1/64) : near ζ i p q = physical i p q := by
  simp only [near,hζ.2.2.1 _ h,one_smul]

theorem shell_integral {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (j : Fin 5) (p : Point) (hp : 0 < p 3) (a b : ℝ) (R : Set Point) (hR : MeasurableSet R)
    (hr : ∀ q ∈ R, near ζ j p q ≠ 0 → q ∈ shell p a b) (ha : 0 ≤ a)
    (hi : Integrable (profile p (bandPower a b (-nu j))) sourceMeasure) :
    IntegrableOn (near ζ j p) R sourceMeasure ∧
    (∫ q in R, ‖near ζ j p q‖ ∂sourceMeasure) ≤ A*∫ q, profile p (bandPower a b (-nu j)) q ∂sourceMeasure := by
  let g := R.indicator (near ζ j p)
  have hg : Measurable g := (measurable_near hζ j p).indicator hR
  have he (q : Point) : ‖g q‖ ≤ A*profile p (bandPower a b (-nu j)) q := by
    by_cases hq : q ∈ R
    · rw [show g q = near ζ j p q from indicator_of_mem hq _]
      by_cases hk : near ζ j p q = 0
      · rw [hk,norm_zero]; exact mul_nonneg hA.1 (profile_nonneg p hp a b _ ha q)
      · have H := shell_dom hA j p hp a b q
        rwa [indicator_of_mem (hr q hq hk)] at H
    · rw [show g q = 0 from indicator_of_not_mem hq _,norm_zero]
      exact mul_nonneg hA.1 (profile_nonneg p hp a b _ ha q)
  have H := (hi.const_mul A).mono' hg.aestronglyMeasurable (.of_forall he)
  refine ⟨(integrable_indicator_iff hR).mp H,?_⟩
  rw [← integral_indicator hR,← integral_const_mul]
  apply integral_mono ((integrable_indicator_iff hR).mpr ((integrable_indicator_iff hR).mp H).norm) (hi.const_mul A)
  intro q
  by_cases hq : q ∈ R <;> simpa [g, hq] using he q

theorem value_absolute {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (p : Point) (hp : 0 < p 3) (R : Set Point) (hR : MeasurableSet R)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/64)
    (hr : ∀ q ∈ R, near ζ 0 p q ≠ 0 → q ∈ shell p a b) :
    IntegrableOn (near ζ 0 p) R sourceMeasure ∧
    (∫ q in R, ‖near ζ 0 p q‖ ∂sourceMeasure) ≤ 32*A*(b-a) := by
  obtain ⟨hi,hv⟩ := value_weight p hp ha hab hb
  obtain ⟨hj,hjv⟩ := shell_integral hζ hA 0 p hp a b R hR hr ha (by simpa [nu] using hi)
  simp [nu] at hjv
  refine ⟨hj,hjv.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hv hA.1]

theorem tangent_absolute {ζ A} (hζ : ZetaAdmSmooth1197 ζ) (hA : Size ζ A)
    (i : Fin 5) (hn : i ≠ 0) (p : Point) (hp : 0 < p 3) (R : Set Point) (hR : MeasurableSet R)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 3/64)
    (hr : ∀ q ∈ R, near ζ i p q ≠ 0 → q ∈ shell p a b) :
    IntegrableOn (near ζ i p) R sourceMeasure ∧
    (∫ q in R, ‖near ζ i p q‖ ∂sourceMeasure) ≤ 32*A*Real.log (b/a) := by
  obtain ⟨hi,hv⟩ := Input3NearVolume.annulus p hp a b ha hab hb
  obtain ⟨hj,hjv⟩ := shell_integral hζ hA i p hp a b R hR hr ha.le (by simpa [nu,hn] using hi)
  simp only [nu,if_neg hn] at hjv
  refine ⟨hj,hjv.trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hv hA.1]

end Input3N2
