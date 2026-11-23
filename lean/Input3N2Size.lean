import Input3NearActionSuppliers
import Input3NearRadialTest
import Input3NearShells
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3NearVolume
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
namespace Input3N2

/-- Sole analytic hypothesis from Written 325 needed for N2. -/
def Size (ζ : ℝ → ℝ) (A : ℝ) : Prop := 0 ≤ A ∧ ∀ (j : Fin 5) (p q : Point), Guard p q →
    ‖near ζ j p q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu j)

theorem size_of_near {ζ A} (h : NearEstimates ζ A) : Size ζ A :=
  ⟨h.1,fun j p q hg => (h.2 j p q hg.1 hg.2.1 hg.2.2).1⟩

theorem measurable_physical (i : Fin 5) (p : Point) : Measurable (physical i p) := by
  classical
  let S := {q : Point | Guard p q}
  have hc : ContinuousOn (physical i p) S := (continuousOn i).comp
    ((continuous_const.prodMk continuous_id).continuousOn) (fun _ h => h)
  have h := hc.measurable_piecewise (continuousOn_const (c := (0 : Input3Shell.Op))) (guardSection_measurable p)
  convert h using 1
  funext q
  by_cases hq : q ∈ S
  · simp [Set.piecewise,hq]
  · simp [Set.piecewise,hq,offGuard i p q hq]

theorem measurable_near {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) (p : Point) :
    Measurable (near ζ i p) :=
  (hζ.1.continuous.measurable.comp ((Input3SourceCutoffs.measurable_radius p).div_const _)).smul (measurable_physical i p)

noncomputable def shell (p : Point) (a b : ℝ) : Set Point := (fun q => rT p q / p 3) ⁻¹' Ioc a b

theorem measurable_shell (p : Point) (a b : ℝ) : MeasurableSet (shell p a b) :=
  measurableSet_Ioc.preimage ((Input3SourceCutoffs.measurable_radius p).div_const _)

theorem value_weight (p : Point) (hp : 0 < p 3) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3/64) :
    Integrable (profile p (bandPower a b (-3))) sourceMeasure ∧
    (∫ q, profile p (bandPower a b (-3)) q ∂sourceMeasure) ≤ 32*(b-a) := by
  let f := bandPower a b (-3)
  let D := Ioc a b
  let g := D.indicator (fun _ => (1:ℝ))
  have he (t : ℝ) : t^3 * f t = g t := by
    by_cases ht : t ∈ D
    · have hpos : 0 < t := lt_of_le_of_lt ha ht.1
      simp only [f,bandPower,g,D,indicator_of_mem ht,Real.rpow_neg hpos.le]
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,mul_inv_cancel₀ (pow_ne_zero 3 hpos.ne')]
    · simp [f,bandPower,g,D,indicator_of_not_mem ht]
  have hg : Integrable g := (integrableOn_const.mpr (Or.inr (measure_Ioc_lt_top (μ := volume)))).integrable_indicator measurableSet_Ioc
  have hval : (∫ t in Ioi (0:ℝ), t^3*f t) = b-a := by
    simp only [he,g,D]
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (show Ioc a b ⊆ Ioi 0 from fun _ ht => lt_of_le_of_lt ha ht.1),
      setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le hab]
  rw [← hval]
  apply uniform_of_one_dimensional p hp f
  · exact (measurable_id.pow measurable_const).indicator measurableSet_Ioc
  · intro t
    by_cases ht : t ∈ D
    · exact (indicator_of_mem ht _).ge.trans' (Real.rpow_nonneg (ha.trans ht.1.le) _)
    · change t ∉ Ioc a b at ht
      simp [f,bandPower,indicator_of_not_mem ht]
  · intro t ht
    exact indicator_of_not_mem (show t ∉ Ioc a b from fun h => (not_lt.mpr (h.2.trans hb)) ht) _
  · simp only [he]; exact hg.integrableOn

theorem point_size {ζ A} (h : Size ζ A) (j : Fin 5) (p q : Point) (hp : 0 < p 3) :
    ‖near ζ j p q‖ ≤ A*((p 3)^3)⁻¹*(rT p q/p 3)^(-nu j) := by
  by_cases hg : Guard p q
  · have H := h.2 j p q hg
    simpa only [Real.rpow_neg hp.le,← Real.rpow_natCast] using H
  · rw [Input3Shell.near,offGuard j p q hg,smul_zero,norm_zero]
    exact mul_nonneg (mul_nonneg h.1 (by positivity)) (Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) hp.le) _)

theorem shell_dom {ζ A} (h : Size ζ A) (j : Fin 5) (p : Point) (hp : 0 < p 3) (a b : ℝ) (q : Point) :
    ‖(shell p a b).indicator (near ζ j p) q‖ ≤ A*profile p (bandPower a b (-nu j)) q := by
  by_cases hq : q ∈ shell p a b
  · simp only [profile,bandPower,indicator_of_mem hq,indicator_of_mem (show rT p q/p 3 ∈ Ioc a b from hq)]
    rw [← mul_assoc]
    exact point_size h j p q hp
  · simp [profile,bandPower,indicator_of_not_mem hq,
      indicator_of_not_mem (show rT p q/p 3 ∉ Ioc a b from hq)]

end Input3N2
