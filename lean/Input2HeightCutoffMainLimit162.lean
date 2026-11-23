import Input2HeightCutoffPairing160
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped Topology InnerProductSpace ComplexInnerProductSpace
namespace Input2HeightCutoffMainLimit162
theorem height_cutoff_main_tendsto
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
  (b0 : ℝ → ℝ) (hb0 : Continuous b0)
  (hunit : ∀ t : ℝ, |b0 t| ≤ 1)
  (hone : ∀ t : ℝ, 2 ≤ t → b0 t = 1) :
  let f : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let a : X3 → CValue :=
    ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue)
  let main : ℝ → X3 → ℂ := fun delta x =>
    ((b0 (x 2 / delta) ^ 2 : ℝ) : ℂ) *
      (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)
  (∀ delta : ℝ, 0 < delta → Integrable (main delta) muX) ∧
    Filter.Tendsto (fun delta : ℝ => ∫ x, main delta x ∂muX)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (⟪(LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX),
        (u : Carrier muX)⟫_ℂ -
        ⟪(u : Carrier muX),
          (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX)⟫_ℂ)) := by
  intro f a main
  -- the two representative pairings of the genuine Lp2 classes u and A u
  have hu1 := L2.integrable_inner (𝕜 := ℂ)
    (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) (u : Carrier muX)
  have hu2 := L2.integrable_inner (𝕜 := ℂ)
    (u : Carrier muX) (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX)
  -- D(x) = <a x, f x> - <f x, a x> is integrable
  have hD : Integrable (fun x : X3 => ⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ) muX :=
    hu1.sub hu2
  -- the cutoff multiplier is continuous, hence a.e. strongly measurable
  have hc2 : Continuous fun x : X3 => x 2 := continuous_apply 2
  have hmeas : ∀ delta : ℝ, AEStronglyMeasurable
      (fun x : X3 => ((b0 (x 2 / delta) ^ 2 : ℝ) : ℂ)) muX := fun delta =>
    (Complex.continuous_ofReal.comp
      ((hb0.comp (hc2.div_const delta)).pow 2)).aestronglyMeasurable
  -- and has norm at most one
  have hbd : ∀ delta : ℝ, ∀ x : X3, ‖((b0 (x 2 / delta) ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    intro delta x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := hunit (x 2 / delta)
    nlinarith [abs_nonneg (b0 (x 2 / delta)), sq_abs (b0 (x 2 / delta))]
  -- integrability of every main_delta
  have hint : ∀ delta : ℝ, Integrable (main delta) muX := fun delta =>
    Integrable.bdd_mul' (c := 1) hD (hmeas delta) (Filter.Eventually.of_forall (hbd delta))
  -- domination ||main_delta|| <= ||D||
  have hbound : ∀ delta : ℝ, ∀ x : X3,
      ‖main delta x‖ ≤ ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖ := by
    intro delta x
    show ‖((b0 (x 2 / delta) ^ 2 : ℝ) : ℂ) * (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)‖ ≤ _
    rw [norm_mul]
    calc ‖((b0 (x 2 / delta) ^ 2 : ℝ) : ℂ)‖ * ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖
        ≤ 1 * ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖ :=
          mul_le_mul_of_nonneg_right (hbd delta x) (norm_nonneg _)
      _ = ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖ := one_mul _
  -- positive height holds muX-a.e.
  have hpos : ∀ᵐ x ∂muX, 0 < x 2 := by
    have hm : MeasurableSet {x : X3 | 0 < x 2} :=
      measurableSet_lt measurable_const (measurable_pi_apply 2)
    exact ae_restrict_mem hm
  -- eventual equality main_delta(x) = D(x) along the whole positive filter
  have hpt : ∀ᵐ x ∂muX, Filter.Tendsto (fun delta : ℝ => main delta x)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)) := by
    filter_upwards [hpos] with x hx
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    have h1 : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Ioi 0), delta < x 2 / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))
    have h2 : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Ioi 0), 0 < delta := self_mem_nhdsWithin
    filter_upwards [h1, h2] with delta hd1 hd2
    have h3 : 2 ≤ x 2 / delta := (le_div_iff₀ hd2).2 (by linarith)
    show ⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ =
      ((b0 (x 2 / delta) ^ 2 : ℝ) : ℂ) * (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ)
    rw [hone _ h3]
    simp
  -- the limit integral is the literal Hilbert-space diagonal defect
  have hval : (∫ x, (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ) ∂muX) =
      ⟪(LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX),
        (u : Carrier muX)⟫_ℂ -
        ⟪(u : Carrier muX),
          (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX)⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    exact integral_sub hu1 hu2
  -- filter dominated convergence on the whole positive filter
  have key : Filter.Tendsto (fun delta : ℝ => ∫ x, main delta x ∂muX)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds (∫ x, (⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ) ∂muX)) :=
    tendsto_integral_filter_of_dominated_convergence (μ := muX)
      (l := nhdsWithin (0 : ℝ) (Ioi 0)) (F := main)
      (fun x : X3 => ‖⟪a x, f x⟫_ℂ - ⟪f x, a x⟫_ℂ‖)
      (Filter.Eventually.of_forall fun delta => (hint delta).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun delta => Filter.Eventually.of_forall (hbound delta))
      hD.norm hpt
  refine ⟨fun delta _ => hint delta, ?_⟩
  rw [hval] at key
  exact key
end Input2HeightCutoffMainLimit162
