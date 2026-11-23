/-
Packet 088, lane A -- UNIFORM convergence of the positive-kernel average.

Classical positive-kernel approximation, run on the accepted 087 kernel package.
Nothing about the fibre `E` is used beyond `NormedAddCommGroup`/`NormedSpace ℝ`/
`CompleteSpace`; in particular NO isometry and NO Hilbert structure is assumed, so
`E` may later be `Fin 24 → ℂ` (sup norm) or `SpatialPoint →L[ℝ] (Fin 24 → ℂ)`.

BOTH endpoint arcs (`θ ≈ 0` and `θ ≈ 2π`) are treated; see `arc_modulus088`.
-/
import KernelFinal087

set_option autoImplicit false

noncomputable section

namespace KWUniform088

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087
open scoped ContDiff
open MeasureTheory

/-- Heine--Cantor on `Icc 0 (2π) ×ˢ C`: a single `δ` controlling `H (θ, z) - f z`
on BOTH endpoint arcs `[0, δ]` and `[2π - δ, 2π]`, uniformly in `z ∈ C`. -/
lemma arc_modulus088 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set SpatialPoint) (hC : IsCompact C)
    (H : ℝ × SpatialPoint → E) (hH : Continuous H)
    (f : SpatialPoint → E)
    (h0 : ∀ z ∈ C, H (0, z) = f z)
    (h2 : ∀ z ∈ C, H (2 * Real.pi, z) = f z)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ Real.pi ∧
      ∀ z ∈ C, ∀ θ ∈ Set.Icc (0 : ℝ) δ ∪ Set.Icc (2 * Real.pi - δ) (2 * Real.pi),
        ‖H (θ, z) - f z‖ ≤ η := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hSc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ C) := isCompact_Icc.prod hC
  have huc : UniformContinuousOn H (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ C) :=
    hSc.uniformContinuousOn_of_continuous hH.continuousOn
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff_le.1 huc η hη
  refine ⟨min δ₀ Real.pi, lt_min hδ₀ hπ, min_le_right _ _, ?_⟩
  have hδa : min δ₀ Real.pi ≤ δ₀ := min_le_left _ _
  have hδb : min δ₀ Real.pi ≤ Real.pi := min_le_right _ _
  intro z hz θ hθ
  rcases hθ with hlo | hhi
  · obtain ⟨hθ0, hθδ⟩ := hlo
    have hmem : ((θ, z) : ℝ × SpatialPoint) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ C :=
      ⟨⟨show (0:ℝ) ≤ θ by linarith, show θ ≤ 2 * Real.pi by linarith⟩, hz⟩
    have hmem0 : (((0 : ℝ), z) : ℝ × SpatialPoint) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ C :=
      ⟨⟨show (0:ℝ) ≤ (0:ℝ) by linarith, show (0:ℝ) ≤ 2 * Real.pi by linarith⟩, hz⟩
    have hd : dist ((θ, z) : ℝ × SpatialPoint) (((0 : ℝ), z) : ℝ × SpatialPoint) ≤ δ₀ := by
      have hrw : dist ((θ, z) : ℝ × SpatialPoint) (((0 : ℝ), z) : ℝ × SpatialPoint)
          = max (dist θ (0 : ℝ)) (dist z z) := Prod.dist_eq
      rw [hrw, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg θ),
        abs_of_nonneg hθ0]
      linarith
    have hcon := hmod _ hmem _ hmem0 hd
    rw [h0 z hz, dist_eq_norm] at hcon
    exact hcon
  · obtain ⟨hθ1, hθ2⟩ := hhi
    have hmem : ((θ, z) : ℝ × SpatialPoint) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ C :=
      ⟨⟨show (0:ℝ) ≤ θ by linarith, show θ ≤ 2 * Real.pi by linarith⟩, hz⟩
    have hmem2 : (((2 * Real.pi : ℝ), z) : ℝ × SpatialPoint)
        ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ C :=
      ⟨⟨show (0:ℝ) ≤ 2 * Real.pi by linarith,
        show (2 * Real.pi : ℝ) ≤ 2 * Real.pi by linarith⟩, hz⟩
    have hd : dist ((θ, z) : ℝ × SpatialPoint) (((2 * Real.pi : ℝ), z) : ℝ × SpatialPoint)
        ≤ δ₀ := by
      have hrw : dist ((θ, z) : ℝ × SpatialPoint) (((2 * Real.pi : ℝ), z) : ℝ × SpatialPoint)
          = max (dist θ (2 * Real.pi : ℝ)) (dist z z) := Prod.dist_eq
      rw [hrw, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _),
        abs_of_nonpos (by linarith : θ - 2 * Real.pi ≤ 0)]
      linarith
    have hcon := hmod _ hmem _ hmem2 hd
    rw [h2 z hz, dist_eq_norm] at hcon
    exact hcon

/-- **Uniform kernel approximation on a compact spatial set.**
For a continuous `H` on `ℝ × SpatialPoint` whose values at the two representatives
`θ = 0` and `θ = 2π` of the identity rotation both equal `f`, the normalised
`K087 N`-average of `H (·, z)` converges to `f z` uniformly for `z` in a compact set. -/
theorem uniform_kernel088 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Set SpatialPoint) (hC : IsCompact C)
    (H : ℝ × SpatialPoint → E) (hH : Continuous H)
    (f : SpatialPoint → E)
    (h0 : ∀ z ∈ C, H (0, z) = f z)
    (h2 : ∀ z ∈ C, H (2 * Real.pi, z) = f z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ z ∈ C,
      ‖((2 * Real.pi)⁻¹ : ℝ) • (∫ θ in (0:ℝ)..(2 * Real.pi), KWKernel087.K087 N θ • H (θ, z))
        - f z‖ < ε := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by linarith
  have hinvpos : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr h2π
  -- uniform bound `M` for `H` on the compact product
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod hC).exists_bound_of_continuousOn
    (f := H) hH.continuousOn
  have hM0 : (0 : ℝ) ≤ max C₀ 0 := le_max_right _ _
  have hMb : ∀ θ : ℝ, ∀ z ∈ C, θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → ‖H (θ, z)‖ ≤ max C₀ 0 := by
    intro θ z hz hθ
    exact le_trans (hC₀ (θ, z) ⟨hθ, hz⟩) (le_max_left _ _)
  -- both endpoint arcs, with modulus `ε/4`
  obtain ⟨δ, hδ, hδπ, harc⟩ :=
    arc_modulus088 C hC H hH f h0 h2 (η := ε / 4) (by linarith)
  have hd1 : (0 : ℝ) ≤ δ := le_of_lt hδ
  have hd2 : δ ≤ 2 * Real.pi - δ := by linarith
  have hd3 : 2 * Real.pi - δ ≤ 2 * Real.pi := by linarith
  -- concentration, scaled by the constant `2M+1`
  have hconc1 : Filter.Tendsto
      (fun N : ℕ => (2 * max C₀ 0 + 1) *
        ((2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ))
      Filter.atTop (nhds 0) := by
    have h := (KWKernelFinal087.kernel_concentration_final087 hδ hδπ).const_mul
      (2 * max C₀ 0 + 1)
    simpa using h
  have hev := hconc1.eventually_lt_const (show (0 : ℝ) < ε / 4 by linarith)
  filter_upwards [hev] with N hN z hz
  -- accepted 087 kernel facts
  have hKnn : ∀ θ : ℝ, 0 ≤ K087 N θ := (KWKernelFinal087.kernel_package_final087 N).1
  have hKc : Continuous (K087 N) := (KWKernelFinal087.kernel_package_final087 N).2.1
  have hmass : ((2 * Real.pi)⁻¹ : ℝ) * ∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ = 1 :=
    (KWKernelFinal087.kernel_package_final087 N).2.2.2.2.1
  have hInt : (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ) = 2 * Real.pi := by
    have h := congrArg (fun t : ℝ => (2 * Real.pi) * t) hmass
    simp only at h
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2π), one_mul, mul_one] at h
    exact h
  -- continuity / integrability
  have hHz : Continuous fun θ : ℝ => H (θ, z) := by
    exact hH.comp (continuous_id.prodMk continuous_const)
  have hg : Continuous fun θ : ℝ => K087 N θ • H (θ, z) := hKc.smul hHz
  have hgd : Continuous fun θ : ℝ => K087 N θ • (H (θ, z) - f z) :=
    hKc.smul (hHz.sub continuous_const)
  -- centre the integrand
  have hsplit0 : ((2 * Real.pi)⁻¹ : ℝ) •
        (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • H (θ, z)) - f z
      = ((2 * Real.pi)⁻¹ : ℝ) •
        (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • (H (θ, z) - f z)) := by
    have he : (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • (H (θ, z) - f z))
        = (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • H (θ, z))
          - (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ) • f z := by
      simp only [smul_sub]
      rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
            ((hKc.smul continuous_const).intervalIntegrable _ _),
        intervalIntegral.integral_smul_const]
    rw [he, hInt, smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt h2π), one_smul]
  rw [hsplit0, norm_smul, Real.norm_eq_abs, abs_of_pos hinvpos]
  -- three-way split of the centred integral
  have hA := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0:ℝ)) (b := δ) (c := 2 * Real.pi - δ)
    (f := fun θ : ℝ => K087 N θ • (H (θ, z) - f z))
    (hgd.intervalIntegrable _ _) (hgd.intervalIntegrable _ _)
  have hB := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0:ℝ)) (b := 2 * Real.pi - δ) (c := 2 * Real.pi)
    (f := fun θ : ℝ => K087 N θ • (H (θ, z) - f z))
    (hgd.intervalIntegrable _ _) (hgd.intervalIntegrable _ _)
  have hsum : (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • (H (θ, z) - f z))
      = (∫ θ in (0:ℝ)..δ, K087 N θ • (H (θ, z) - f z))
        + (∫ θ in δ..(2 * Real.pi - δ), K087 N θ • (H (θ, z) - f z))
        + (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ • (H (θ, z) - f z)) := by
    rw [← hB, ← hA]
  have htri : ‖∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • (H (θ, z) - f z)‖
      ≤ ‖∫ θ in (0:ℝ)..δ, K087 N θ • (H (θ, z) - f z)‖
        + ‖∫ θ in δ..(2 * Real.pi - δ), K087 N θ • (H (θ, z) - f z)‖
        + ‖∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ • (H (θ, z) - f z)‖ := by
    rw [hsum]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  -- low arc
  have hP1 : ‖∫ θ in (0:ℝ)..δ, K087 N θ • (H (θ, z) - f z)‖
      ≤ (ε / 4) * ∫ θ in (0:ℝ)..δ, K087 N θ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hd1).trans ?_
    have hmon : (∫ θ in (0:ℝ)..δ, ‖K087 N θ • (H (θ, z) - f z)‖)
        ≤ ∫ θ in (0:ℝ)..δ, (ε / 4) * K087 N θ := by
      refine intervalIntegral.integral_mono_on hd1 (hgd.norm.intervalIntegrable _ _)
        ((continuous_const.mul hKc).intervalIntegrable _ _) ?_
      intro θ hθ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hKnn θ)]
      calc K087 N θ * ‖H (θ, z) - f z‖ ≤ K087 N θ * (ε / 4) :=
            mul_le_mul_of_nonneg_left (harc z hz θ (Or.inl hθ)) (hKnn θ)
        _ = (ε / 4) * K087 N θ := mul_comm _ _
    rwa [intervalIntegral.integral_const_mul] at hmon
  -- high arc
  have hP3 : ‖∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ • (H (θ, z) - f z)‖
      ≤ (ε / 4) * ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hd3).trans ?_
    have hmon : (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), ‖K087 N θ • (H (θ, z) - f z)‖)
        ≤ ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), (ε / 4) * K087 N θ := by
      refine intervalIntegral.integral_mono_on hd3 (hgd.norm.intervalIntegrable _ _)
        ((continuous_const.mul hKc).intervalIntegrable _ _) ?_
      intro θ hθ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hKnn θ)]
      calc K087 N θ * ‖H (θ, z) - f z‖ ≤ K087 N θ * (ε / 4) :=
            mul_le_mul_of_nonneg_left (harc z hz θ (Or.inr hθ)) (hKnn θ)
        _ = (ε / 4) * K087 N θ := mul_comm _ _
    rwa [intervalIntegral.integral_const_mul] at hmon
  -- middle band
  have hP2 : ‖∫ θ in δ..(2 * Real.pi - δ), K087 N θ • (H (θ, z) - f z)‖
      ≤ (2 * max C₀ 0) * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hd2).trans ?_
    have hmon : (∫ θ in δ..(2 * Real.pi - δ), ‖K087 N θ • (H (θ, z) - f z)‖)
        ≤ ∫ θ in δ..(2 * Real.pi - δ), (2 * max C₀ 0) * K087 N θ := by
      refine intervalIntegral.integral_mono_on hd2 (hgd.norm.intervalIntegrable _ _)
        ((continuous_const.mul hKc).intervalIntegrable _ _) ?_
      intro θ hθ
      obtain ⟨hθ1, hθ2⟩ := hθ
      have hb : ‖H (θ, z) - f z‖ ≤ 2 * max C₀ 0 := by
        have e1 : ‖H (θ, z)‖ ≤ max C₀ 0 :=
          hMb θ z hz ⟨by linarith, by linarith⟩
        have e2 : ‖f z‖ ≤ max C₀ 0 := by
          rw [← h0 z hz]
          exact hMb 0 z hz ⟨le_refl (0 : ℝ), by linarith⟩
        calc ‖H (θ, z) - f z‖ ≤ ‖H (θ, z)‖ + ‖f z‖ := norm_sub_le _ _
          _ ≤ 2 * max C₀ 0 := by linarith
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hKnn θ)]
      calc K087 N θ * ‖H (θ, z) - f z‖ ≤ K087 N θ * (2 * max C₀ 0) :=
            mul_le_mul_of_nonneg_left hb (hKnn θ)
        _ = (2 * max C₀ 0) * K087 N θ := mul_comm _ _
    rwa [intervalIntegral.integral_const_mul] at hmon
  -- mass bookkeeping
  have hKA := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0:ℝ)) (b := δ) (c := 2 * Real.pi - δ) (f := fun θ : ℝ => K087 N θ)
    (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)
  have hKB := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0:ℝ)) (b := 2 * Real.pi - δ) (c := 2 * Real.pi) (f := fun θ : ℝ => K087 N θ)
    (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)
  have hKsum : (∫ θ in (0:ℝ)..δ, K087 N θ) + (∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
      + (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ) = 2 * Real.pi := by
    rw [hKA, hKB, hInt]
  have hKA0 : (0:ℝ) ≤ ∫ θ in (0:ℝ)..δ, K087 N θ :=
    intervalIntegral.integral_nonneg hd1 (fun u _ => hKnn u)
  have hKB0 : (0:ℝ) ≤ ∫ θ in δ..(2 * Real.pi - δ), K087 N θ :=
    intervalIntegral.integral_nonneg hd2 (fun u _ => hKnn u)
  have hKD0 : (0:ℝ) ≤ ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ :=
    intervalIntegral.integral_nonneg hd3 (fun u _ => hKnn u)
  -- normalised masses
  have hta : (0:ℝ) ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..δ, K087 N θ :=
    mul_nonneg (le_of_lt hinvpos) hKA0
  have htb : (0:ℝ) ≤ (2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ :=
    mul_nonneg (le_of_lt hinvpos) hKB0
  have htd : (0:ℝ) ≤ (2 * Real.pi)⁻¹ * ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ :=
    mul_nonneg (le_of_lt hinvpos) hKD0
  have hone : (2 * Real.pi)⁻¹ * (∫ θ in (0:ℝ)..δ, K087 N θ)
      + (2 * Real.pi)⁻¹ * (∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
      + (2 * Real.pi)⁻¹ * (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ) = 1 := by
    rw [← mul_add, ← mul_add, hKsum]
    exact inv_mul_cancel₀ (ne_of_gt h2π)
  -- middle band is small for this `N`
  have hmid : (2 * max C₀ 0) * ((2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
      < ε / 4 := by
    refine lt_of_le_of_lt ?_ hN
    exact mul_le_mul_of_nonneg_right (by linarith) htb
  -- assemble
  have hIb : ‖∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • (H (θ, z) - f z)‖
      ≤ (ε / 4) * (∫ θ in (0:ℝ)..δ, K087 N θ)
        + (2 * max C₀ 0) * (∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
        + (ε / 4) * (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ) :=
    htri.trans (add_le_add (add_le_add hP1 hP2) hP3)
  have hfin := mul_le_mul_of_nonneg_left hIb (le_of_lt hinvpos)
  refine lt_of_le_of_lt hfin ?_
  have hexp : (2 * Real.pi)⁻¹ * ((ε / 4) * (∫ θ in (0:ℝ)..δ, K087 N θ)
        + (2 * max C₀ 0) * (∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
        + (ε / 4) * (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ))
      = (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..δ, K087 N θ)
        + (2 * max C₀ 0) * ((2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
        + (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ) := by
    ring
  rw [hexp]
  have hsc : (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..δ, K087 N θ)
      + (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
      + (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ)
      = ε / 4 := by
    calc (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..δ, K087 N θ)
          + (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
          + (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ)
        = (ε / 4) * ((2 * Real.pi)⁻¹ * (∫ θ in (0:ℝ)..δ, K087 N θ)
            + (2 * Real.pi)⁻¹ * (∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
            + (2 * Real.pi)⁻¹ * (∫ θ in (2 * Real.pi - δ)..(2 * Real.pi), K087 N θ)) := by
          ring
      _ = (ε / 4) * 1 := by rw [hone]
      _ = ε / 4 := by ring
  have hnn : (0:ℝ) ≤ (ε / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ) :=
    mul_nonneg (by linarith) htb
  linarith [hsc, hmid, hnn, hε]

end KWUniform088

end

#print axioms KWUniform088.uniform_kernel088
