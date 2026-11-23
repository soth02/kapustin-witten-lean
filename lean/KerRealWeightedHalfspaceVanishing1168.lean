import KerRealScalarBallMeanTrace1140
import KerRealFixedHeightStripComparison1166

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealWeightedHalfspaceVanishing1168
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KerRealScalarBallMeanTrace1140
open MeasureTheory Filter Set
open scoped ContDiff Topology

theorem update_laplacian1168 (h : SpatialPoint → ℝ) (z : SpatialPoint) :
    (∑ j : Fin 3, deriv (deriv (fun t => h (Function.update z j t))) (z j)) =
      KWCoordinateLaplacian.laplacian (fun p => h ![p.1, p.2.1, p.2.2])
        (z 0, z 1, z 2) := by
  have hx : (fun t => h (Function.update z 0 t)) =
      (fun t => h ![t, z 1, z 2]) := by
    funext t
    congr 1
    ext i
    fin_cases i <;> simp
  have hw : (fun t => h (Function.update z 1 t)) =
      (fun t => h ![z 0, t, z 2]) := by
    funext t
    congr 1
    ext i
    fin_cases i <;> simp
  have hy : (fun t => h (Function.update z 2 t)) =
      (fun t => h ![z 0, z 1, t]) := by
    funext t
    congr 1
    ext i
    fin_cases i <;> simp
  simp only [Fin.sum_univ_three]
  rw [hx, hw, hy]
  rfl

theorem second_update_congr1168 (f g : SpatialPoint → ℝ)
    (he : ∀ z ∈ spatialH, f z = g z) (z : SpatialPoint) (hz : z ∈ spatialH)
    (j : Fin 3) :
    deriv (deriv (fun t => f (Function.update z j t))) (z j) =
      deriv (deriv (fun t => g (Function.update z j t))) (z j) := by
  have hneigh : f =ᶠ[𝓝 z] g := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hz]
      with w hw
    exact he w hw
  have hu : Tendsto (fun t : ℝ => Function.update z j t) (𝓝 (z j)) (𝓝 z) := by
    simpa only [id_eq, Function.update_eq_self] using
      (((continuous_const : Continuous (fun _ : ℝ => z)).update j
        (continuous_id : Continuous (fun t : ℝ => t))).tendsto (z j) :
        Tendsto (fun t : ℝ => Function.update z j t) (𝓝 (z j))
          (𝓝 (Function.update z j (z j))))
  exact (hneigh.comp_tendsto hu).deriv.deriv_eq

theorem scalar_weighted_halfspace_liouville1140
    (h : SpatialPoint → ℝ)
    (h_smooth : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) h spatialH)
    (h_nonneg : ∀ z ∈ spatialH, 0 ≤ h z)
    (h_subharm : ∀ z ∈ spatialH,
      0 ≤ KWCoordinateLaplacian.laplacian (fun p => h ![p.1, p.2.1, p.2.2]) (z 0, z 1, z 2))
    (h_int : Integrable (fun z : SpatialPoint => h z / (z 2)^4) spatialMeasure) :
    ∀ z ∈ spatialH, h z = 0 := by
  obtain ⟨hb, htail, hext⟩ :=
    subharmonic_linear_tail_and_floor_trace1140 h h_smooth h_nonneg h_subharm h_int
  obtain ⟨g, hgc, hge, hgf⟩ := hext
  let c : ℝ := 243 / (8 * Real.pi)
  let K : ℝ := ∫ w : SpatialPoint, h w / (w 2)^4 ∂spatialMeasure
  let T : ℝ → ℝ := fun a => ∫ w in {w : SpatialPoint | a ≤ w 2},
    h w / (w 2)^4 ∂spatialMeasure
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK : 0 ≤ K := integral_nonneg_of_ae (weighted_nonneg_ae h h_nonneg)
  have hT : ∀ a, 0 ≤ T a := fun a =>
    integral_nonneg_of_ae (ae_restrict_of_ae (weighted_nonneg_ae h h_nonneg))
  have hbound : ∀ z ∈ spatialH, h z ≤ c * z 2 * K := by
    intro z hz
    exact (hb z hz).trans (mul_le_mul_of_nonneg_left
      (weighted_tail_le_total h h_nonneg h_int _) (mul_nonneg hc hz.le))
  have hstrip : ∀ Y : ℝ, 0 < Y → ∀ z : SpatialPoint,
      0 ≤ z 2 → z 2 ≤ Y → g z ≤ (c * T (Y / 2)) * z 2 := by
    intro Y hY
    apply KerRealFixedHeightStripComparison1166.fixed_height_strip_comparison1166
      Y (c * T (Y / 2)) (c * Y * K) g hY (mul_nonneg hc (hT _))
      (mul_nonneg (mul_nonneg hc hY.le) hK)
    · exact hgc.mono (fun _ hz => hz.1)
    · exact (h_smooth.mono (fun _ hz => hz.1)).congr (fun z hz => hge z hz.1)
    · intro z hz _
      have he : (∑ j : Fin 3, deriv (deriv (fun t => g (Function.update z j t))) (z j)) =
          ∑ j : Fin 3, deriv (deriv (fun t => h (Function.update z j t))) (z j) := by
        apply Finset.sum_congr rfl
        intro j _
        exact second_update_congr1168 g h hge z hz j
      rw [he, update_laplacian1168]
      exact h_subharm z hz
    · exact hgf
    · intro z hz0 hzY
      by_cases hz : 0 < z 2
      · rw [hge z hz]
        exact (hbound z hz).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzY hc) hK)
      · rw [hgf z (by linarith)]
        exact mul_nonneg (mul_nonneg hc hY.le) hK
    · intro z hz
      rw [hge z (show z ∈ spatialH from by change 0 < z 2; linarith)]
      have hbz := hb z (show z ∈ spatialH from by change 0 < z 2; linarith)
      rw [hz] at hbz
      simpa only [c, T, mul_assoc, mul_left_comm, mul_comm] using hbz
  intro z hz
  have ht : Tendsto (fun Y : ℝ => (c * T (Y / 2)) * z 2) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun Y : ℝ => Y / 2) atTop atTop :=
      tendsto_id.atTop_div_const (by norm_num)
    simpa only [mul_zero, zero_mul] using ((htail.comp hhalf).const_mul c).mul_const (z 2)
  have hle : ∀ᶠ Y : ℝ in atTop, h z ≤ (c * T (Y / 2)) * z 2 := by
    filter_upwards [eventually_ge_atTop (z 2)] with Y hY
    rw [← hge z hz]
    exact hstrip Y (lt_of_lt_of_le hz hY) z hz.le hY
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht hle) (h_nonneg z hz)

end KerRealWeightedHalfspaceVanishing1168
