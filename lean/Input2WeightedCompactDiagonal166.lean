import Input2HeightCutoffProfile165
import Input2HeightCutoffShellBound162
import Input2HeightCutoffMainLimit162
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ContDiff Topology InnerProductSpace ComplexInnerProductSpace
namespace Input2WeightedCompactDiagonal166
theorem error_tendsto_and_diagonal
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
  (K : Set X3) (hK : IsCompact K)
  (hu : ∀ᵐ x ∂muX, x ∉ K →
    ((u : Carrier muX) : X3 → CValue) x = 0)
  (hmass : Integrable (fun x : X3 =>
    ‖((u : Carrier muX) : X3 → CValue) x‖ ^ 2 / x 2) muX) :
  let f : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let b0 : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  let theta : ℝ → X3 → ℝ := fun delta x => b0 (x 2 / delta)
  let error : ℝ → X3 → ℂ := fun delta x =>
    ((theta delta x *
      fderiv ℝ (theta delta) x (Pi.single (2 : Fin 3) 1) : ℝ) : ℂ) *
      (⟪KWPairPrincipal314.principal 2 (f x), f x⟫_ℂ -
        ⟪f x, KWPairPrincipal314.principal 2 (f x)⟫_ℂ)
  (∀ delta : ℝ, 0 < delta → Integrable (error delta) muX) ∧
    Filter.Tendsto (fun delta : ℝ => ∫ x, error delta x ∂muX)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (0 : ℂ)) ∧
    ⟪(LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX),
      (u : Carrier muX)⟫_ℂ =
      ⟪(u : Carrier muX),
        (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX)⟫_ℂ := by
  intro f b0 theta error
  -- accepted809: ONE explicit profile, ONE nonnegative scaled bound B before every delta
  obtain ⟨hb0, hunit0, -, hone0, B, hB, hfam⟩ :=
    Input2HeightCutoffProfile165.smooth_step_cutoff_family
  -- accepted SHELL806 at every positive delta: genuine integrability and a.e. shell domination
  have hshellAll : ∀ delta : ℝ, 0 < delta →
      Integrable (error delta) muX ∧
        ∀ᵐ x ∂muX, ‖error delta x‖ ≤ (2 * B) *
          ({x : X3 | delta < x 2 ∧ x 2 < 2 * delta}.indicator
            (fun x : X3 => ‖f x‖ ^ 2 / x 2) x) := by
    intro delta hdelta
    obtain ⟨hcd, hbd, hz, htan, hdz, hsc⟩ := hfam delta hdelta
    have hunitd : ∀ x : X3, |theta delta x| ≤ 1 := fun x => hunit0 (x 2 / delta)
    obtain ⟨-, hI, hA, -⟩ :=
      Input2HeightCutoffShellBound162.height_cutoff_shell_bound d hs u K hK hu delta hdelta
        (theta delta) hcd hbd hz htan B hB hunitd hdz hsc
    exact ⟨hI, hA⟩
  have hint : ∀ delta : ℝ, 0 < delta → Integrable (error delta) muX :=
    fun delta hdelta => (hshellAll delta hdelta).1
  -- the shell indicator of the mass is below the absolute mass, pointwise
  have hind : ∀ (s : Set X3) (x : X3),
      s.indicator (fun x : X3 => ‖f x‖ ^ 2 / x 2) x ≤ ‖‖f x‖ ^ 2 / x 2‖ := by
    intro s x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact le_abs_self _
    · rw [Set.indicator_of_not_mem hx]
      exact norm_nonneg _
  -- ONE parameter-independent integrable majorant (2B)|mass|, from the retained hmass
  have hbint : Integrable (fun x : X3 => (2 * B) * ‖‖f x‖ ^ 2 / x 2‖) muX :=
    hmass.norm.const_mul (2 * B)
  have hmeas : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (error delta) muX := by
    filter_upwards [self_mem_nhdsWithin] with delta hd
    exact (hint delta hd).aestronglyMeasurable
  have hbound : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ᵐ x ∂muX, ‖error delta x‖ ≤ (2 * B) * ‖‖f x‖ ^ 2 / x 2‖ := by
    filter_upwards [self_mem_nhdsWithin] with delta hd
    filter_upwards [(hshellAll delta hd).2] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_left (hind _ x) (by linarith))
  -- positive height holds muX-a.e.
  have hpos : ∀ᵐ x ∂muX, 0 < x 2 := by
    have hm : MeasurableSet {x : X3 | 0 < x 2} :=
      measurableSet_lt measurable_const (measurable_pi_apply 2)
    exact ae_restrict_mem hm
  -- a.e. eventual vanishing of the literal error along the whole positive filter
  have hlim : ∀ᵐ x ∂muX, Filter.Tendsto (fun delta : ℝ => error delta x)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (0 : ℂ)) := by
    filter_upwards [hpos] with x hx
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    have h1 : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Ioi 0), delta < x 2 / 2 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (by linarith))
    have h2 : ∀ᶠ delta in nhdsWithin (0 : ℝ) (Ioi 0), 0 < delta := self_mem_nhdsWithin
    filter_upwards [h1, h2] with delta hd1 hd2
    obtain ⟨-, -, -, -, hdz, -⟩ := hfam delta hd2
    have hd : fderiv ℝ (theta delta) x (Pi.single (2 : Fin 3) 1) = 0 :=
      hdz x (Or.inr (by linarith))
    show (0 : ℂ) = ((theta delta x * fderiv ℝ (theta delta) x (Pi.single (2 : Fin 3) 1) : ℝ) : ℂ) *
      (⟪KWPairPrincipal314.principal 2 (f x), f x⟫_ℂ -
        ⟪f x, KWPairPrincipal314.principal 2 (f x)⟫_ℂ)
    rw [hd, mul_zero, Complex.ofReal_zero, zero_mul]
  -- pinned filter dominated convergence (eventual measurability and bounds)
  have hT0 := tendsto_integral_filter_of_dominated_convergence (μ := muX)
    (l := nhdsWithin (0 : ℝ) (Ioi 0)) (F := error) (f := fun _ : X3 => (0 : ℂ))
    (fun x : X3 => (2 * B) * ‖‖f x‖ ^ 2 / x 2‖) hmeas hbound hbint hlim
  have hT : Filter.Tendsto (fun delta : ℝ => ∫ x, error delta x ∂muX)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (0 : ℂ)) := by
    simpa only [integral_zero] using hT0
  refine ⟨hint, hT, ?_⟩
  -- accepted MAIN806 at the same b0
  obtain ⟨-, hMt⟩ := Input2HeightCutoffMainLimit162.height_cutoff_main_tendsto d hs u b0
    hb0.continuous hunit0 hone0
  have hsum := hMt.add hT
  rw [← sub_eq_zero]
  refine (add_zero _).symm.trans ?_
  refine tendsto_nhds_unique hsum (tendsto_const_nhds.congr' ?_)
  -- accepted794 at every positive delta and the SAME K: main + error = 0
  filter_upwards [self_mem_nhdsWithin] with delta hd
  obtain ⟨hcd, hbd, hz, htan, -, -⟩ := hfam delta hd
  obtain ⟨-, -, hP⟩ := Input2HeightCutoffPairing160.height_cutoff_pairing d hs u K hK hu delta hd
    (theta delta) hcd hbd hz htan
  exact hP.symm
end Input2WeightedCompactDiagonal166
