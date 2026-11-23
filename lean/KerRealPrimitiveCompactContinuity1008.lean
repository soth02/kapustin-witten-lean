import KerRealCompactPrimitiveBound1004
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealPrimitiveCompactContinuity1008
noncomputable abbrev hardy908 := KerRealCompactPrimitiveBound1004.hardy908
noncomputable abbrev loIntegrand908 := KerRealCompactPrimitiveBound1004.loIntegrand908

/-- The original lower primitive, unfolded once at an arbitrary spatial point. -/
theorem psi_eq1008 (d : Data) (f : Field) (z : SpatialPoint) :
    psi d f z = ∫ s in (0 : ℝ)..z 2, loIntegrand908 d f ![z 0, z 1, s] :=
  rfl

/-- Truncated lower primitive: integrate from `δ` to `max (z 2) δ`, clamping the height at `δ`. -/
noncomputable def trunc1008 (d : Data) (f : Field) (δ : ℝ) (z : SpatialPoint) : PairValue :=
  ∫ s in δ..max (z 2) δ, loIntegrand908 d f ![z 0, z 1, max s δ]

/-- The clamped lift `(z, s) ↦ (z 0, z 1, max s δ)` is continuous. -/
theorem clamp_continuous1008 (δ : ℝ) :
    Continuous (fun p : SpatialPoint × ℝ => (![p.1 0, p.1 1, max p.2 δ] : SpatialPoint)) :=
  ((continuous_apply 0).comp continuous_fst).matrixVecCons
    (((continuous_apply 1).comp continuous_fst).matrixVecCons
      ((continuous_snd.max continuous_const).matrixVecCons continuous_const))

/-- For `δ > 0` the truncated primitive is continuous on all of space (genuine two-variable
parametric-integral continuity: integrand and upper endpoint both move). -/
theorem trunc_continuous1008 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (trunc1008 d f δ) := by
  have hG : Continuous (Function.uncurry
      (fun (z : SpatialPoint) (s : ℝ) => loIntegrand908 d f ![z 0, z 1, max s δ])) :=
    (KerRealEveryFibreInterval1003.lo_continuousOn1003 d hs f hf).comp_continuous
      (clamp_continuous1008 δ)
      (fun p => show (0 : ℝ) < max p.2 δ from lt_of_lt_of_le hδ (le_max_right _ _))
  have hend : Continuous (fun z : SpatialPoint => max (z 2) δ) :=
    (continuous_apply 2).max continuous_const
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hG hend

/-- On the closed half-space, the error of the truncation is the original primitive at the
lowered height `min (z 2) δ`. Uses accepted1003's every-fibre interval integrability. -/
theorem psi_sub_trunc1008 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    {δ : ℝ} (hδ : 0 < δ) (z : SpatialPoint) :
    psi d f z - trunc1008 d f δ z = psi d f ![z 0, z 1, min (z 2) δ] := by
  have htr : trunc1008 d f δ z =
      ∫ s in δ..max (z 2) δ, loIntegrand908 d f ![z 0, z 1, s] := by
    unfold trunc1008
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [Set.uIcc_of_le (le_max_right _ _)] at hs'
    show loIntegrand908 d f ![z 0, z 1, max s δ] = loIntegrand908 d f ![z 0, z 1, s]
    rw [max_eq_left hs'.1]
  have hpm : psi d f ![z 0, z 1, min (z 2) δ] =
      ∫ s in (0 : ℝ)..min (z 2) δ, loIntegrand908 d f ![z 0, z 1, s] := rfl
  rw [htr, hpm, psi_eq1008]
  rcases le_total (z 2) δ with h | h
  · rw [max_eq_right h, min_eq_left h, intervalIntegral.integral_same, sub_zero]
  · rw [max_eq_left h, min_eq_right h]
    have hI : ∀ y : ℝ, 0 < y →
        IntervalIntegrable (fun s => loIntegrand908 d f ![z 0, z 1, s]) volume 0 y :=
      fun y hy => KerRealEveryFibreInterval1003.all_fibre_interval908 d hs f hf hE hker
        ![z 0, z 1] y hy
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI δ hδ)
      ((hI δ hδ).symm.trans (hI (z 2) (hδ.trans_le h)))]
    abel

/-- Eventually as `δ → 0⁺`: `0 < δ ≤ 1` and `|B| δ^(3/2) < ε`. -/
theorem eventually_small1008 (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 ∧ |B| * δ ^ (3/2 : ℝ) < ε := by
  have hlim : Tendsto (fun δ : ℝ => |B| * δ ^ (3/2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ => |B| * δ ^ (3/2 : ℝ)) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3/2))
    have h0 : |B| * (0 : ℝ) ^ (3/2 : ℝ) = 0 := by
      rw [Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0), mul_zero]
    have ht := hc.tendsto 0
    rw [h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h1, h2, hlim.eventually_lt_const hε] with δ a b c
  exact ⟨a, b, c⟩

/-- `A * m^(3/2) ≤ |A| * δ^(3/2)` for `0 ≤ m ≤ δ` (no sign of `A` needed). -/
theorem coeff_le1008 (A m δ : ℝ) (hm : 0 ≤ m) (hmδ : m ≤ δ) :
    A * m ^ (3/2 : ℝ) ≤ |A| * δ ^ (3/2 : ℝ) :=
  calc A * m ^ (3/2 : ℝ) ≤ |A| * m ^ (3/2 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (Real.rpow_nonneg hm _)
    _ ≤ |A| * δ ^ (3/2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm hmδ (by norm_num)) (abs_nonneg A)

/-- Compact-uniform convergence of the truncations to the original primitive, on
`{z | (z 0, z 1) ∈ K, 0 ≤ z 2 ≤ Y}`. Uses accepted1004's bound with `C` fixed before `z, δ`. -/
theorem trunc_uniform1008 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (K : Set (Fin 2 → ℝ)) (hK : IsCompact K) (Y : ℝ) (hY : 0 < Y) :
    TendstoUniformlyOn (fun δ z => trunc1008 d f δ z) (psi d f) (𝓝[>] (0 : ℝ))
      {z : SpatialPoint | (![z 0, z 1] : Fin 2 → ℝ) ∈ K ∧ 0 ≤ z 2 ∧ z 2 ≤ Y} := by
  obtain ⟨C, -, hb⟩ := KerRealCompactPrimitiveBound1004.compact_primitive_bound908 d hs K hK Y hY
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_small1008 ((2/3 : ℝ) * C * hardy908 f) ε hε]
    with δ ⟨hδ, _, hsmall⟩
  intro z ⟨hzK, hz0, hzY⟩
  rw [dist_eq_norm, psi_sub_trunc1008 d hs f hf hE hker hδ z]
  have hm0 : 0 ≤ min (z 2) δ := le_min hz0 hδ.le
  have hb' := hb f hf hE hker ![z 0, z 1] hzK (min (z 2) δ) hm0 ((min_le_left _ _).trans hzY)
  calc ‖psi d f ![z 0, z 1, min (z 2) δ]‖
      ≤ (2/3 : ℝ) * C * hardy908 f * (min (z 2) δ) ^ (3/2 : ℝ) := hb'
    _ ≤ |(2/3 : ℝ) * C * hardy908 f| * δ ^ (3/2 : ℝ) :=
        coeff_le1008 _ _ _ hm0 (min_le_right _ _)
    _ < ε := hsmall

/-- The horizontal projection `z ↦ (z 0, z 1)` is continuous. -/
theorem horiz_continuous1008 :
    Continuous (fun z : SpatialPoint => (![z 0, z 1] : Fin 2 → ℝ)) :=
  (continuous_apply 0).matrixVecCons ((continuous_apply 1).matrixVecCons continuous_const)

theorem literal_primitive_continuous908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) :
    ContinuousOn (psi d f) {z | 0 ≤ z 2} ∧
    ∀ K : Set (Fin 2 → ℝ), IsCompact K →
      TendstoUniformlyOn (fun y q => psi d f ![q 0,q 1,y]) (fun _ => 0)
        (nhdsWithin 0 (Ioi 0)) K := by
  refine ⟨?_, ?_⟩
  · intro w hw
    have hw0 : 0 ≤ w 2 := hw
    set K : Set (Fin 2 → ℝ) := Metric.closedBall (![w 0, w 1] : Fin 2 → ℝ) 1 with hKdef
    set Y : ℝ := w 2 + 1 with hYdef
    set S : Set SpatialPoint :=
      {z : SpatialPoint | (![z 0, z 1] : Fin 2 → ℝ) ∈ K ∧ 0 ≤ z 2 ∧ z 2 ≤ Y} with hSdef
    have hY : 0 < Y := by rw [hYdef]; linarith
    have hU : IsOpen {z : SpatialPoint |
        (![z 0, z 1] : Fin 2 → ℝ) ∈ Metric.ball (![w 0, w 1] : Fin 2 → ℝ) 1 ∧ z 2 < Y} :=
      (Metric.isOpen_ball.preimage horiz_continuous1008).inter
        (isOpen_lt (continuous_apply 2) continuous_const)
    have hwU : w ∈ {z : SpatialPoint |
        (![z 0, z 1] : Fin 2 → ℝ) ∈ Metric.ball (![w 0, w 1] : Fin 2 → ℝ) 1 ∧ z 2 < Y} :=
      ⟨Metric.mem_ball_self one_pos, by rw [hYdef]; linarith⟩
    have hSnhds : S ∈ 𝓝[{z : SpatialPoint | 0 ≤ z 2}] w :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _ (hU.mem_nhds hwU))
        (fun z hz => ⟨Metric.ball_subset_closedBall hz.2.1, hz.1, hz.2.2.le⟩)
    have hwS : w ∈ S := ⟨Metric.mem_closedBall_self zero_le_one, hw0, by rw [hYdef]; linarith⟩
    have hcont : ContinuousOn (psi d f) S :=
      (trunc_uniform1008 d hs f hf hE hker K (isCompact_closedBall _ _) Y hY).continuousOn
        (Filter.mem_of_superset self_mem_nhdsWithin
          (fun δ (hδ : 0 < δ) => (trunc_continuous1008 d hs f hf hδ).continuousOn))
    exact (hcont w hwS).mono_of_mem_nhdsWithin hSnhds
  · intro K hK
    obtain ⟨C, -, hb⟩ :=
      KerRealCompactPrimitiveBound1004.compact_primitive_bound908 d hs K hK 1 one_pos
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_small1008 ((2/3 : ℝ) * C * hardy908 f) ε hε]
      with y ⟨hy, hy1, hsmall⟩
    intro q hq
    rw [dist_eq_norm, zero_sub, norm_neg]
    calc ‖psi d f ![q 0, q 1, y]‖
        ≤ (2/3 : ℝ) * C * hardy908 f * y ^ (3/2 : ℝ) := hb f hf hE hker q hq y hy.le hy1
      _ ≤ |(2/3 : ℝ) * C * hardy908 f| * y ^ (3/2 : ℝ) :=
          coeff_le1008 _ _ _ hy.le le_rfl
      _ < ε := hsmall

end KerRealPrimitiveCompactContinuity1008
