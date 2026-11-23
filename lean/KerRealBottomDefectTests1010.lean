import KerRealCompactPrimitiveBound1004
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealBottomDefectTests1010

noncomputable abbrev hardy908 := KerRealCompactPrimitiveBound1004.hardy908
noncomputable abbrev loIntegrand908 := KerRealCompactPrimitiveBound1004.loIntegrand908

@[default_instance, reducible] noncomputable local instance defaultMeasureSpaceFin21010 :
    MeasureSpace (Fin 2 → ℝ) := inferInstance

noncomputable def defectTest1908 (d : Data) (f : Field) (φ : (Fin 2 → ℝ) → ℝ) (y : ℝ) : ℝ :=
  -(∫ q, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)
       + psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1))
  - ∫ q, weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q

noncomputable def defectTest2908 (d : Data) (f : Field) (φ : (Fin 2 → ℝ) → ℝ) (y : ℝ) : ℝ :=
  -(∫ q, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)
       - psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0))
  - ∫ q, weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q

/-- Exact definitional body match for the first horizontal defect test pairing. -/
theorem defectTest1908_eq1010 (d : Data) (f : Field) (φ : (Fin 2 → ℝ) → ℝ) (y : ℝ) :
    defectTest1908 d f φ y =
      -(∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)
           + psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1))
      - ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q :=
  rfl

/-- Exact definitional body match for the second horizontal defect test pairing. -/
theorem defectTest2908_eq1010 (d : Data) (f : Field) (φ : (Fin 2 → ℝ) → ℝ) (y : ℝ) :
    defectTest2908 d f φ y =
      -(∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)
           - psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0))
      - ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q :=
  rfl

theorem vec2_eq1010 (q : Fin 2 → ℝ) : (![q 0, q 1] : Fin 2 → ℝ) = q := by
  ext i
  fin_cases i <;> rfl

theorem update0_eq1010 (q : Fin 2 → ℝ) (s : ℝ) :
    Function.update q 0 s = ![s, q 1] := by
  ext i
  fin_cases i <;> simp [Function.update_apply]

theorem update1_eq1010 (q : Fin 2 → ℝ) (s : ℝ) :
    Function.update q 1 s = ![q 0, s] := by
  ext i
  fin_cases i <;> simp [Function.update_apply]

/-- First coordinate slice derivative equals directional Fréchet derivative along `Pi.single 0 1`. -/
theorem deriv0_eq_fderiv1010 (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (q : Fin 2 → ℝ) :
    deriv (fun s => φ ![s, q 1]) (q 0) = fderiv ℝ φ q (Pi.single 0 1) := by
  have hup : (fun s => φ ![s, q 1]) = (fun s => φ (Function.update q 0 s)) :=
    funext (fun s => congrArg φ (update0_eq1010 q s).symm)
  rw [hup]
  have hd := (hφ.differentiable (by simp) q).hasFDerivAt
  have hl := hd.comp_hasDerivAt_of_eq (q 0) (hasDerivAt_update q 0 (q 0)) (by simp)
  exact hl.deriv

/-- Second coordinate slice derivative equals directional Fréchet derivative along `Pi.single 1 1`. -/
theorem deriv1_eq_fderiv1010 (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (q : Fin 2 → ℝ) :
    deriv (fun s => φ ![q 0, s]) (q 1) = fderiv ℝ φ q (Pi.single 1 1) := by
  have hup : (fun s => φ ![q 0, s]) = (fun s => φ (Function.update q 1 s)) :=
    funext (fun s => congrArg φ (update1_eq1010 q s).symm)
  rw [hup]
  have hd := (hφ.differentiable (by simp) q).hasFDerivAt
  have hl := hd.comp_hasDerivAt_of_eq (q 1) (hasDerivAt_update q 1 (q 1)) (by simp)
  exact hl.deriv

theorem deriv0_contDiff1010 (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) := by
  have he : (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) =
      (fun q : Fin 2 → ℝ => fderiv ℝ φ q (Pi.single 0 1)) :=
    funext (deriv0_eq_fderiv1010 φ hφ)
  rw [he]
  exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem deriv1_contDiff1010 (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) := by
  have he : (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) =
      (fun q : Fin 2 → ℝ => fderiv ℝ φ q (Pi.single 1 1)) :=
    funext (deriv1_eq_fderiv1010 φ hφ)
  rw [he]
  exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Outside `tsupport φ`, `φ` and both coordinate derivatives vanish. -/
theorem phi_eq_zero_of_not_mem_tsupport1010 (φ : (Fin 2 → ℝ) → ℝ) {q : Fin 2 → ℝ}
    (hq : q ∉ tsupport φ) : φ q = 0 :=
  image_eq_zero_of_nmem_tsupport hq

theorem deriv0_eq_zero_of_not_mem_tsupport1010 (φ : (Fin 2 → ℝ) → ℝ) {q : Fin 2 → ℝ}
    (hq : q ∉ tsupport φ) : deriv (fun s => φ ![s, q 1]) (q 0) = 0 := by
  have hzero : φ =ᶠ[𝓝 q] 0 := not_mem_tsupport_iff_eventuallyEq.mp hq
  have hc : Continuous (fun s : ℝ => (![s, q 1] : Fin 2 → ℝ)) :=
    continuous_id.matrixVecCons (continuous_const.matrixVecCons continuous_const)
  have htend : Tendsto (fun s : ℝ => (![s, q 1] : Fin 2 → ℝ)) (𝓝 (q 0)) (𝓝 q) := by
    have hat : ContinuousAt (fun s : ℝ => (![s, q 1] : Fin 2 → ℝ)) (q 0) := hc.continuousAt
    simpa [vec2_eq1010 q] using hat.tendsto
  have hev : (fun s : ℝ => φ ![s, q 1]) =ᶠ[𝓝 (q 0)] (fun _ : ℝ => (0 : ℝ)) :=
    htend.eventually hzero
  exact hev.deriv_eq.trans (deriv_const (q 0) (0 : ℝ))

theorem deriv1_eq_zero_of_not_mem_tsupport1010 (φ : (Fin 2 → ℝ) → ℝ) {q : Fin 2 → ℝ}
    (hq : q ∉ tsupport φ) : deriv (fun s => φ ![q 0, s]) (q 1) = 0 := by
  have hzero : φ =ᶠ[𝓝 q] 0 := not_mem_tsupport_iff_eventuallyEq.mp hq
  have hc : Continuous (fun s : ℝ => (![q 0, s] : Fin 2 → ℝ)) :=
    continuous_const.matrixVecCons (continuous_id.matrixVecCons continuous_const)
  have htend : Tendsto (fun s : ℝ => (![q 0, s] : Fin 2 → ℝ)) (𝓝 (q 1)) (𝓝 q) := by
    have hat : ContinuousAt (fun s : ℝ => (![q 0, s] : Fin 2 → ℝ)) (q 1) := hc.continuousAt
    simpa [vec2_eq1010 q] using hat.tendsto
  have hev : (fun s : ℝ => φ ![q 0, s]) =ᶠ[𝓝 (q 1)] (fun _ : ℝ => (0 : ℝ)) :=
    htend.eventually hzero
  exact hev.deriv_eq.trans (deriv_const (q 1) (0 : ℝ))

/-- Common compact support `K = tsupport φ` containing the supports and topological supports
of `φ` and both horizontal coordinate derivatives. -/
theorem common_compact_support1010 (φ : (Fin 2 → ℝ) → ℝ) (hφc : HasCompactSupport φ) :
    IsCompact (tsupport φ) ∧
    Function.support φ ⊆ tsupport φ ∧
    Function.support (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) ⊆ tsupport φ ∧
    Function.support (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) ⊆ tsupport φ ∧
    tsupport (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) ⊆ tsupport φ ∧
    tsupport (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) ⊆ tsupport φ ∧
    HasCompactSupport (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) ∧
    HasCompactSupport (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) := by
  have hs0 : Function.support (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) ⊆
      tsupport φ := by
    intro q hq
    by_contra hnot
    exact hq (deriv0_eq_zero_of_not_mem_tsupport1010 φ hnot)
  have hs1 : Function.support (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) ⊆
      tsupport φ := by
    intro q hq
    by_contra hnot
    exact hq (deriv1_eq_zero_of_not_mem_tsupport1010 φ hnot)
  have ht0 : tsupport (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) ⊆ tsupport φ :=
    closure_minimal hs0 (isClosed_tsupport φ)
  have ht1 : tsupport (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) ⊆ tsupport φ :=
    closure_minimal hs1 (isClosed_tsupport φ)
  refine ⟨hφc, subset_tsupport φ, hs0, hs1, ht0, ht1,
    HasCompactSupport.of_support_subset_isCompact hφc hs0,
    HasCompactSupport.of_support_subset_isCompact hφc hs1⟩

/-- Truncated horizontal slice of `psi` at height `y`, integrating from `δ` to `max y δ`. -/
noncomputable def psiTrunc1010 (d : Data) (f : Field) (y δ : ℝ) (q : Fin 2 → ℝ) : PairValue :=
  ∫ s in δ..max y δ, loIntegrand908 d f ![q 0, q 1, max s δ]

theorem clamp_slice_continuous1010 (δ : ℝ) :
    Continuous (fun p : (Fin 2 → ℝ) × ℝ => (![p.1 0, p.1 1, max p.2 δ] : SpatialPoint)) :=
  ((continuous_apply 0).comp continuous_fst).matrixVecCons
    (((continuous_apply 1).comp continuous_fst).matrixVecCons
      ((continuous_snd.max continuous_const).matrixVecCons continuous_const))

theorem psiTrunc_continuous1010 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (y : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (psiTrunc1010 d f y δ) := by
  have hG : Continuous (Function.uncurry
      (fun (q : Fin 2 → ℝ) (s : ℝ) => loIntegrand908 d f ![q 0, q 1, max s δ])) :=
    (KerRealEveryFibreInterval1003.lo_continuousOn1003 d hs f hf).comp_continuous
      (clamp_slice_continuous1010 δ)
      (fun p => show (0 : ℝ) < max p.2 δ from lt_of_lt_of_le hδ (le_max_right _ _))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (q : Fin 2 → ℝ) (s : ℝ) => loIntegrand908 d f ![q 0, q 1, max s δ]) hG δ (max y δ)

theorem psi_sub_psiTrunc1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (y : ℝ) {δ : ℝ} (hδ : 0 < δ) (q : Fin 2 → ℝ) :
    psi d f ![q 0, q 1, y] - psiTrunc1010 d f y δ q = psi d f ![q 0, q 1, min y δ] := by
  have htr : psiTrunc1010 d f y δ q =
      ∫ s in δ..max y δ, loIntegrand908 d f ![q 0, q 1, s] := by
    unfold psiTrunc1010
    apply intervalIntegral.integral_congr
    intro s hs'
    rw [Set.uIcc_of_le (le_max_right _ _)] at hs'
    show loIntegrand908 d f ![q 0, q 1, max s δ] = loIntegrand908 d f ![q 0, q 1, s]
    rw [max_eq_left hs'.1]
  have hpm : psi d f ![q 0, q 1, min y δ] =
      ∫ s in (0 : ℝ)..min y δ, loIntegrand908 d f ![q 0, q 1, s] := rfl
  rw [htr, hpm, KerRealCompactPrimitiveBound1004.psi_eq1004]
  rcases le_total y δ with h | h
  · rw [max_eq_right h, min_eq_left h, intervalIntegral.integral_same, sub_zero]
  · rw [max_eq_left h, min_eq_right h]
    have hI : ∀ u : ℝ, 0 < u →
        IntervalIntegrable (fun s => loIntegrand908 d f ![q 0, q 1, s]) volume 0 u :=
      fun u hu => KerRealEveryFibreInterval1003.all_fibre_interval908 d hs f hf hE hker q u hu
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI δ hδ)
      ((hI δ hδ).symm.trans (hI y (hδ.trans_le h)))]
    abel

theorem tendsto_const_mul_rpow_three_halves1010 (A : ℝ) :
    Tendsto (fun y : ℝ => A * y ^ (3/2 : ℝ)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hc : Continuous (fun y : ℝ => A * y ^ (3/2 : ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3/2))
  have h0 : A * (0 : ℝ) ^ (3/2 : ℝ) = 0 := by
    rw [Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0), mul_zero]
  have ht := hc.tendsto 0
  rw [h0] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem tendsto_const_mul_sqrt1010 (A : ℝ) :
    Tendsto (fun y : ℝ => A * Real.sqrt y) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hc : Continuous (fun y : ℝ => A * Real.sqrt y) :=
    continuous_const.mul Real.continuous_sqrt
  have h0 : A * Real.sqrt 0 = 0 := by rw [Real.sqrt_zero, mul_zero]
  have ht := hc.tendsto 0
  rw [h0] at ht
  exact ht.mono_left nhdsWithin_le_nhds

theorem psi_slice_continuousOn1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (K : Set (Fin 2 → ℝ)) (hK : IsCompact K) {y : ℝ} (hy : 0 ≤ y) :
    ContinuousOn (fun q : Fin 2 → ℝ => psi d f ![q 0, q 1, y]) K := by
  obtain ⟨C, -, hb⟩ :=
    KerRealCompactPrimitiveBound1004.compact_primitive_bound908 d hs K hK 1 one_pos
  have hunif : TendstoUniformlyOn (psiTrunc1010 d f y)
      (fun q : Fin 2 → ℝ => psi d f ![q 0, q 1, y]) (nhdsWithin 0 (Ioi 0)) K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim := (tendsto_const_mul_rpow_three_halves1010
      (|(2/3 : ℝ) * C * hardy908 f|)).eventually_lt_const hε
    have h1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), 0 < δ := self_mem_nhdsWithin
    have h2 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Ioi 0), δ ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
    filter_upwards [h1, h2, hlim] with δ hδ hδ1 hsmall q hq
    rw [dist_eq_norm, psi_sub_psiTrunc1010 d hs f hf hE hker y hδ q]
    have hm0 : 0 ≤ min y δ := le_min hy hδ.le
    have hmδ : min y δ ≤ δ := min_le_right y δ
    have hm1 : min y δ ≤ 1 := hmδ.trans hδ1
    calc ‖psi d f ![q 0, q 1, min y δ]‖
        ≤ (2/3 : ℝ) * C * hardy908 f * (min y δ) ^ (3/2 : ℝ) :=
          hb f hf hE hker q hq (min y δ) hm0 hm1
      _ ≤ |(2/3 : ℝ) * C * hardy908 f| * (min y δ) ^ (3/2 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hm0 _)
      _ ≤ |(2/3 : ℝ) * C * hardy908 f| * δ ^ (3/2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0 hmδ (by norm_num)) (abs_nonneg _)
      _ < ε := hsmall
  exact hunif.continuousOn (Filter.mem_of_superset self_mem_nhdsWithin
    (fun δ (hδ : 0 < δ) => (psiTrunc_continuous1010 d hs f hf y hδ).continuousOn))

theorem psi_slice_continuous1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    {y : ℝ} (hy : 0 ≤ y) :
    Continuous (fun q : Fin 2 → ℝ => psi d f ![q 0, q 1, y]) := by
  rw [continuous_iff_continuousAt]
  intro q₀
  have hcont := psi_slice_continuousOn1010 d hs f hf hE hker
    (Metric.closedBall q₀ 1) (isCompact_closedBall q₀ 1) hy
  exact hcont.continuousAt (Metric.closedBall_mem_nhds q₀ zero_lt_one)

theorem slice_point_continuous1010 (y : ℝ) :
    Continuous (fun q : Fin 2 → ℝ => (![q 0, q 1, y] : SpatialPoint)) :=
  (continuous_apply 0).matrixVecCons
    ((continuous_apply 1).matrixVecCons (continuous_const.matrixVecCons continuous_const))

theorem weight_co_slice_continuous1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (k : ℕ)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun q : Fin 2 → ℝ => weight d ![q 0, q 1, y] * co 3 k f ![q 0, q 1, y]) := by
  have hmaps : MapsTo (fun q : Fin 2 → ℝ => (![q 0, q 1, y] : SpatialPoint)) univ spatialH :=
    fun _ _ => hy
  have hw : Continuous (fun q : Fin 2 → ℝ => weight d ![q 0, q 1, y]) :=
    (KerRealEveryFibreInterval1003.weight_continuousOn1003 d hs).comp_continuous
      (slice_point_continuous1010 y) (fun q => hmaps (mem_univ q))
  have hco : Continuous (fun q : Fin 2 → ℝ => co 3 k f ![q 0, q 1, y]) :=
    (KerRealEveryFibreInterval1003.co_continuousOn1003 f hf 3 k).comp_continuous
      (slice_point_continuous1010 y) (fun q => hmaps (mem_univ q))
  exact hw.mul hco

/-- Every horizontal test integrand in `defectTest1908` and `defectTest2908` is genuinely
Bochner integrable on `Fin 2 → ℝ` at each height `y > 0`. -/
theorem defect_terms_integrable1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun q : Fin 2 → ℝ => psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)) ∧
    Integrable (fun q : Fin 2 → ℝ => psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1)) ∧
    Integrable (fun q : Fin 2 → ℝ => psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)) ∧
    Integrable (fun q : Fin 2 → ℝ => psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0)) ∧
    Integrable (fun q : Fin 2 → ℝ =>
      psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0) +
      psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1)) ∧
    Integrable (fun q : Fin 2 → ℝ =>
      psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1) -
      psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0)) ∧
    Integrable (fun q : Fin 2 → ℝ => weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q) ∧
    Integrable (fun q : Fin 2 → ℝ => weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q) := by
  have hsupp := common_compact_support1010 φ hφc
  have hpsi : Continuous (fun q : Fin 2 → ℝ => psi d f ![q 0, q 1, y]) :=
    psi_slice_continuous1010 d hs f hf hE hker hy.le
  have hpsi0 : Continuous (fun q : Fin 2 → ℝ => psi d f ![q 0, q 1, y] 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp hpsi
  have hpsi1 : Continuous (fun q : Fin 2 → ℝ => psi d f ![q 0, q 1, y] 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp hpsi
  have hd0c : Continuous (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) :=
    (deriv0_contDiff1010 φ hφ).continuous
  have hd1c : Continuous (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) :=
    (deriv1_contDiff1010 φ hφ).continuous
  have hi00 : Integrable (fun q : Fin 2 → ℝ =>
      psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)) :=
    (hpsi0.mul hd0c).integrable_of_hasCompactSupport hsupp.2.2.2.2.2.2.1.mul_left
  have hi11 : Integrable (fun q : Fin 2 → ℝ =>
      psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1)) :=
    (hpsi1.mul hd1c).integrable_of_hasCompactSupport hsupp.2.2.2.2.2.2.2.mul_left
  have hi01 : Integrable (fun q : Fin 2 → ℝ =>
      psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)) :=
    (hpsi0.mul hd1c).integrable_of_hasCompactSupport hsupp.2.2.2.2.2.2.2.mul_left
  have hi10 : Integrable (fun q : Fin 2 → ℝ =>
      psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0)) :=
    (hpsi1.mul hd0c).integrable_of_hasCompactSupport hsupp.2.2.2.2.2.2.1.mul_left
  have hw0 : Integrable (fun q : Fin 2 → ℝ =>
      weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q) :=
    ((weight_co_slice_continuous1010 d hs f hf 0 hy).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  have hw1 : Integrable (fun q : Fin 2 → ℝ =>
      weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q) :=
    ((weight_co_slice_continuous1010 d hs f hf 1 hy).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  exact ⟨hi00, hi11, hi01, hi10, hi00.add hi11, hi01.sub hi10, hw0, hw1⟩

/-- Pointwise coordinate bound for `PairValue` on `Fin 2`. -/
theorem pair_coord_abs_le_norm1010 (v : PairValue) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h

/-- Support-localized product bound: if `g` vanishes outside `K` and `|F q| ≤ M` on `K`,
then `‖F q * g q‖ ≤ M * ‖g q‖` for all `q`. -/
theorem norm_mul_le_of_support_subset1010 {K : Set (Fin 2 → ℝ)} {F g : (Fin 2 → ℝ) → ℝ} {M : ℝ}
    (hg : ∀ q, q ∉ K → g q = 0) (hF : ∀ q ∈ K, |F q| ≤ M) (q : Fin 2 → ℝ) :
    ‖F q * g q‖ ≤ M * ‖g q‖ := by
  by_cases hq : q ∈ K
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hF q hq) (abs_nonneg (g q))
  · rw [hg q hq, mul_zero, norm_zero, mul_zero]

/-- Integral norm bound for a product when `g` is integrable and supported in `K`. -/
theorem norm_integral_mul_le_of_support_subset1010 {K : Set (Fin 2 → ℝ)} {F g : (Fin 2 → ℝ) → ℝ}
    {M : ℝ} (hgi : Integrable g) (hg : ∀ q, q ∉ K → g q = 0) (hF : ∀ q ∈ K, |F q| ≤ M) :
    ‖∫ q : Fin 2 → ℝ, F q * g q‖ ≤ M * ∫ q : Fin 2 → ℝ, ‖g q‖ := by
  calc ‖∫ q : Fin 2 → ℝ, F q * g q‖
      ≤ ∫ q : Fin 2 → ℝ, M * ‖g q‖ :=
        norm_integral_le_of_norm_le (hgi.norm.const_mul M)
          (Filter.Eventually.of_forall (norm_mul_le_of_support_subset1010 hg hF))
    _ = M * ∫ q : Fin 2 → ℝ, ‖g q‖ := integral_const_mul M (fun q => ‖g q‖)

/-- Explicit `O(y^(3/2))` primitive-test and `O(sqrt y)` weighted `A/B`-test bounds on the
common compact support `K = tsupport φ`, with constants chosen before `f` and `y`. -/
theorem defect_term_bounds1010 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Field),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH →
      Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure →
      (∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) →
      ∀ y : ℝ, 0 < y → y ≤ 1 →
        ‖∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)
             + psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1)‖ ≤
          (2/3 : ℝ) * C * hardy908 f *
            ((∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![s,q 1]) (q 0)‖) +
             (∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![q 0,s]) (q 1)‖)) * y ^ (3/2 : ℝ) ∧
        ‖∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)
             - psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0)‖ ≤
          (2/3 : ℝ) * C * hardy908 f *
            ((∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![q 0,s]) (q 1)‖) +
             (∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![s,q 1]) (q 0)‖)) * y ^ (3/2 : ℝ) ∧
        ‖∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q‖ ≤
          C * hardy908 f * (∫ q : Fin 2 → ℝ, ‖φ q‖) * Real.sqrt y ∧
        ‖∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q‖ ≤
          C * hardy908 f * (∫ q : Fin 2 → ℝ, ‖φ q‖) * Real.sqrt y := by
  obtain ⟨C₀, hC₀, hdom⟩ :=
    KerRealWeightedCompactDomination1002.weighted_compact_domination908 d hs (tsupport φ) hφc 1 one_pos
  obtain ⟨C₂, hC₂, hprim⟩ :=
    KerRealCompactPrimitiveBound1004.compact_primitive_bound908 d hs (tsupport φ) hφc 1 one_pos
  refine ⟨max C₀ C₂, lt_max_of_lt_left hC₀, ?_⟩
  intro f hf hE hker y hy0 hy1
  set C := max C₀ C₂
  have hC₀_le : C₀ ≤ C := le_max_left C₀ C₂
  have hC₂_le : C₂ ≤ C := le_max_right C₀ C₂
  have hhardy : 0 ≤ hardy908 f := Real.sqrt_nonneg _
  have hy32 : 0 ≤ y ^ (3/2 : ℝ) := Real.rpow_nonneg hy0.le _
  have hysqrt : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hsupp := common_compact_support1010 φ hφc
  have hd0i : Integrable (fun q : Fin 2 → ℝ => deriv (fun s => φ ![s, q 1]) (q 0)) :=
    (deriv0_contDiff1010 φ hφ).continuous.integrable_of_hasCompactSupport hsupp.2.2.2.2.2.2.1
  have hd1i : Integrable (fun q : Fin 2 → ℝ => deriv (fun s => φ ![q 0, s]) (q 1)) :=
    (deriv1_contDiff1010 φ hφ).continuous.integrable_of_hasCompactSupport hsupp.2.2.2.2.2.2.2
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hterms := defect_terms_integrable1010 d hs f hf hE hker φ hφ hφc hy0
  have hpsi_bd : ∀ (i : Fin 2), ∀ q ∈ tsupport φ,
      |psi d f ![q 0, q 1, y] i| ≤ (2/3 : ℝ) * C * hardy908 f * y ^ (3/2 : ℝ) := by
    intro i q hq
    calc |psi d f ![q 0, q 1, y] i|
        ≤ ‖psi d f ![q 0, q 1, y]‖ := pair_coord_abs_le_norm1010 _ i
      _ ≤ (2/3 : ℝ) * C₂ * hardy908 f * y ^ (3/2 : ℝ) :=
          hprim f hf hE hker q hq y hy0.le hy1
      _ ≤ (2/3 : ℝ) * C * hardy908 f * y ^ (3/2 : ℝ) := by
          gcongr
  have hw0_bd : ∀ q ∈ tsupport φ,
      |weight d ![q 0, q 1, y] * co 3 0 f ![q 0, q 1, y]| ≤
        C * hardy908 f * Real.sqrt y := by
    intro q hq
    calc |weight d ![q 0, q 1, y] * co 3 0 f ![q 0, q 1, y]|
        ≤ C₀ * hardy908 f * Real.sqrt y := (hdom f hf hE hker q hq y hy0 hy1).2.1
      _ ≤ C * hardy908 f * Real.sqrt y := by gcongr
  have hw1_bd : ∀ q ∈ tsupport φ,
      |weight d ![q 0, q 1, y] * co 3 1 f ![q 0, q 1, y]| ≤
        C * hardy908 f * Real.sqrt y := by
    intro q hq
    calc |weight d ![q 0, q 1, y] * co 3 1 f ![q 0, q 1, y]|
        ≤ C₀ * hardy908 f * Real.sqrt y := (hdom f hf hE hker q hq y hy0 hy1).2.2
      _ ≤ C * hardy908 f * Real.sqrt y := by gcongr
  have hb00 := norm_integral_mul_le_of_support_subset1010 hd0i
    (fun _ => deriv0_eq_zero_of_not_mem_tsupport1010 φ) (hpsi_bd 0)
  have hb11 := norm_integral_mul_le_of_support_subset1010 hd1i
    (fun _ => deriv1_eq_zero_of_not_mem_tsupport1010 φ) (hpsi_bd 1)
  have hb01 := norm_integral_mul_le_of_support_subset1010 hd1i
    (fun _ => deriv1_eq_zero_of_not_mem_tsupport1010 φ) (hpsi_bd 0)
  have hb10 := norm_integral_mul_le_of_support_subset1010 hd0i
    (fun _ => deriv0_eq_zero_of_not_mem_tsupport1010 φ) (hpsi_bd 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_add hterms.1 hterms.2.1]
    calc ‖(∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)) +
          (∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1))‖
        ≤ ‖∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)‖ +
          ‖∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1)‖ := norm_add_le _ _
      _ ≤ (2/3 : ℝ) * C * hardy908 f * y ^ (3/2 : ℝ) *
            (∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![s,q 1]) (q 0)‖) +
          (2/3 : ℝ) * C * hardy908 f * y ^ (3/2 : ℝ) *
            (∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![q 0,s]) (q 1)‖) := add_le_add hb00 hb11
      _ = (2/3 : ℝ) * C * hardy908 f *
            ((∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![s,q 1]) (q 0)‖) +
             (∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![q 0,s]) (q 1)‖)) * y ^ (3/2 : ℝ) := by ring
  · rw [integral_sub hterms.2.2.1 hterms.2.2.2.1]
    calc ‖(∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)) -
          (∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0))‖
        ≤ ‖∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)‖ +
          ‖∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0)‖ := norm_sub_le _ _
      _ ≤ (2/3 : ℝ) * C * hardy908 f * y ^ (3/2 : ℝ) *
            (∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![q 0,s]) (q 1)‖) +
          (2/3 : ℝ) * C * hardy908 f * y ^ (3/2 : ℝ) *
            (∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![s,q 1]) (q 0)‖) := add_le_add hb01 hb10
      _ = (2/3 : ℝ) * C * hardy908 f *
            ((∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![q 0,s]) (q 1)‖) +
             (∫ q : Fin 2 → ℝ, ‖deriv (fun s => φ ![s,q 1]) (q 0)‖)) * y ^ (3/2 : ℝ) := by ring
  · calc ‖∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q‖
        ≤ C * hardy908 f * Real.sqrt y * (∫ q : Fin 2 → ℝ, ‖φ q‖) :=
          norm_integral_mul_le_of_support_subset1010 hφi
            (fun _ => phi_eq_zero_of_not_mem_tsupport1010 φ) hw0_bd
      _ = C * hardy908 f * (∫ q : Fin 2 → ℝ, ‖φ q‖) * Real.sqrt y := by ring
  · calc ‖∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q‖
        ≤ C * hardy908 f * Real.sqrt y * (∫ q : Fin 2 → ℝ, ‖φ q‖) :=
          norm_integral_mul_le_of_support_subset1010 hφi
            (fun _ => phi_eq_zero_of_not_mem_tsupport1010 φ) hw1_bd
      _ = C * hardy908 f * (∫ q : Fin 2 → ℝ, ‖φ q‖) * Real.sqrt y := by ring

theorem defect_test_bottom908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    Tendsto (defectTest1908 d f φ) (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    Tendsto (defectTest2908 d f φ) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨C, -, hbd⟩ := defect_term_bounds1010 d hs φ hφ hφc
  have h1 : ∀ᶠ y in nhdsWithin (0 : ℝ) (Ioi 0), 0 < y := self_mem_nhdsWithin
  have h2 : ∀ᶠ y in nhdsWithin (0 : ℝ) (Ioi 0), y ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
  have hp1 : Tendsto (fun y : ℝ =>
      ∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)
         + psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    squeeze_zero_norm'
      (by filter_upwards [h1, h2] with y hy0 hy1; exact (hbd f hf hE hker y hy0 hy1).1)
      (tendsto_const_mul_rpow_three_halves1010 _)
  have hp2 : Tendsto (fun y : ℝ =>
      ∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)
         - psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    squeeze_zero_norm'
      (by filter_upwards [h1, h2] with y hy0 hy1; exact (hbd f hf hE hker y hy0 hy1).2.1)
      (tendsto_const_mul_rpow_three_halves1010 _)
  have hw0 : Tendsto (fun y : ℝ =>
      ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    squeeze_zero_norm'
      (by filter_upwards [h1, h2] with y hy0 hy1; exact (hbd f hf hE hker y hy0 hy1).2.2.1)
      (tendsto_const_mul_sqrt1010 _)
  have hw1 : Tendsto (fun y : ℝ =>
      ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    squeeze_zero_norm'
      (by filter_upwards [h1, h2] with y hy0 hy1; exact (hbd f hf hE hker y hy0 hy1).2.2.2)
      (tendsto_const_mul_sqrt1010 _)
  refine ⟨?_, ?_⟩
  · simpa [defectTest1908] using hp1.neg.sub hw0
  · simpa [defectTest2908] using hp2.neg.sub hw1

end KerRealBottomDefectTests1010
