import Input2SphereCValueSmoothApprox341
import Input2SphereSmoothHeightApprox341
import Mathlib.MeasureTheory.Function.ContinuousMapDense
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
namespace Input2RepresentedCoreDensity341

theorem represented_core_dense
    : let sigmaPlus : Measure Sphere3 :=
        (volume : Measure Euc3).toSphere.restrict
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
      let K := Lp CValue 2 sigmaPlus
      ∀ (C : Submodule ℂ K)
        (hC : ∀ x : K, x ∈ C ↔
          ∃ f : Euc3 → CValue,
            (ContDiff ℝ ∞ f ∧
              tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
                {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
            ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus,
              hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
        (x : K) (ε : ℝ), 0 < ε →
        ∃ y : C, ‖(y : K) - x‖ < ε := by
  intro sigmaPlus K C hC x ε hε
  haveI : CompactSpace Sphere3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  haveI : IsFiniteMeasure sigmaPlus := by
    show IsFiniteMeasure ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    infer_instance
  haveI : sigmaPlus.WeaklyRegular := inferInstance
  have h3 : 0 < ε / 3 := by positivity
  -- error 1: a continuous sphere datum `g`, by density of `C(Sphere3, CValue)` in `K`
  obtain ⟨g, hg⟩ := (ContinuousMap.toLp_denseRange (E := CValue) (μ := sigmaPlus) (𝕜 := ℂ)
    (p := 2) ENNReal.two_ne_top).exists_dist_lt x h3
  rw [dist_eq_norm, norm_sub_rev] at hg
  -- the constant `m` of the continuous-to-`Lp` bound, and the uniform tolerance `η`
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ,
      m = (measureUnivNNReal sigmaPlus : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm_def ▸ Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hm1 : 0 < m + 1 := by linarith
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = ε / (3 * (m + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := hη_def ▸ div_pos hε (by linarith)
  have hmη : m * η < ε / 3 := by
    have key : m * η = ε / 3 * (m / (m + 1)) := by
      rw [hη_def]
      field_simp
      ring
    rw [key]
    exact mul_lt_of_lt_one_right h3 ((div_lt_one hm1).2 (by linarith))
  -- error 2: one globally smooth ambient `F`, uniformly `η`-close to `g` on the full sphere
  obtain ⟨F, hFs, hFg⟩ :=
    Input2SphereCValueSmoothApprox341.uniform_ambient_cvalue_smooth_approx
      (⇑g) g.continuous η hη
  have hFmem : MemLp (fun n : Sphere3 => F (n : Euc3)) 2 sigmaPlus :=
    Input2AngularCoreSubmodule336.smooth_restriction_memLp F hFs
  have herr2 : ‖hFmem.toLp (fun n : Sphere3 => F (n : Euc3)) -
      ContinuousMap.toLp (E := CValue) 2 sigmaPlus ℂ g‖ ≤ m * η := by
    have hb := Lp.norm_le_of_ae_bound (μ := sigmaPlus) (p := 2)
      (f := hFmem.toLp (fun n : Sphere3 => F (n : Euc3)) -
        ContinuousMap.toLp (E := CValue) 2 sigmaPlus ℂ g) hη.le (by
      filter_upwards [Lp.coeFn_sub (hFmem.toLp (fun n : Sphere3 => F (n : Euc3)))
          (ContinuousMap.toLp (E := CValue) 2 sigmaPlus ℂ g), hFmem.coeFn_toLp,
        ContinuousMap.coeFn_toLp (E := CValue) (p := 2) (μ := sigmaPlus) (𝕜 := ℂ) g]
        with n h1 h2 h3'
      rw [h1, Pi.sub_apply, h2, h3']
      exact (hFg n).le)
    rw [hm_def]
    exact hb
  -- error 3: the single height cutoff `Q` of the SAME `F`, whose class lies in `C`
  obtain ⟨δ, hδ, -, hrest⟩ :=
    Input2SphereSmoothHeightApprox341.smooth_height_cutoff_approx F hFs hFmem (ε / 3) h3
  obtain ⟨⟨hQs, hQsupp⟩, hQmem, hQerr⟩ := hrest
  have hsuppZ : tsupport (fun n : Sphere3 =>
      (fun q : Euc3 => Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • F q) (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} :=
    hQsupp.trans fun n hn => lt_of_lt_of_le hδ hn
  have hmemC : hQmem.toLp _ ∈ C :=
    (hC _).2 ⟨fun q : Euc3 => Real.smoothTransition ((q (2 : Fin 3) - δ) / δ) • F q,
      ⟨hQs, hsuppZ⟩, hQmem, rfl⟩
  refine ⟨⟨hQmem.toLp _, hmemC⟩, ?_⟩
  have hT1 := norm_sub_le_norm_sub_add_norm_sub (hQmem.toLp _)
    (hFmem.toLp (fun n : Sphere3 => F (n : Euc3))) x
  have hT2 := norm_sub_le_norm_sub_add_norm_sub
    (hFmem.toLp (fun n : Sphere3 => F (n : Euc3)))
    (ContinuousMap.toLp (E := CValue) 2 sigmaPlus ℂ g) x
  exact lt_of_le_of_lt hT1 (by linarith)

end Input2RepresentedCoreDensity341
