import A3ApproximationOrdinaryFrames

noncomputable section
namespace KWA3ApproximationOrdinaryLimits
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWStaticKWAlgebra
open KWA3ApproximationOrdinaryFrames KWOrdinaryFrameFields Set Filter
open scoped Topology

theorem compact_direction_spin_bounds (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ W : ℝ, 0 ≤ W ∧ ∀ q ∈ K,
      ‖omega d s q‖ ≤ W ∧ ∀ y ∈ Icc (0:ℝ) 1,
        ‖frameDirection d s (extendPoint q y)‖ ≤ L := by
  have he : Continuous (fun z : BoundaryPoint × ℝ => extendPoint z.1 z.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [extendPoint] <;> fun_prop
  have hf := (frame_direction_smooth d hd s hg).continuous.comp he
  obtain ⟨L,hL⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
  have hw : Continuous (omega d s) := by
    apply continuous_pi; intro a
    apply continuous_pi; intro b
    apply continuous_pi; intro i
    exact (KWTargetFrameConnectionSmoothness.omega_smooth d hd s hg a b i).continuous
  obtain ⟨W,hW⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max 0 L,le_max_left _ _,max 0 W,le_max_left _ _,?_⟩
  intro q hq
  exact ⟨(hW q hq).trans (le_max_right _ _),fun y hy =>
    (hL (q,y) ⟨hq,hy⟩).trans (le_max_right _ _)⟩

theorem scaled_collar_connection_zero (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K)
    (hz : TendstoUniformlyOn (fun y q => y • (staticBackground d).1 (extendPoint q y))
      (fun _ => 0) (𝓝[>] 0) K) :
    TendstoUniformlyOn (fun y q => y • (collar d s).1 (extendPoint q y))
      (fun _ => 0) (𝓝[>] 0) K := by
  obtain ⟨L,hL,W,hW,hb⟩ := compact_direction_spin_bounds d hd s hg K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have he := Metric.tendstoUniformlyOn_iff.mp hz (eps/2) (half_pos heps)
  have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, y < eps/(6*(W+1)) :=
    (eventually_lt_nhds (by positivity : 0 < eps/(6*(W+1)))).filter_mono nhdsWithin_le_nhds
  filter_upwards [he,hy,self_mem_nhdsWithin] with y he hy hy0 q hq
  have hpos : 0 < y := hy0
  have hs : ‖y • (staticBackground d).1 (extendPoint q y)‖ < eps/2 := by
    simpa only [dist_zero_left] using he q hq
  have hdif := KWA1CollarComparison.connection_norm_bound d s (extendPoint q y) hpos
  have hproj : boundaryPoint (extendPoint q y) = q := by ext i; fin_cases i <;> rfl
  rw [hproj] at hdif
  have hdif' : ‖y • ((collar d s).1 (extendPoint q y)-(staticBackground d).1 (extendPoint q y))‖ ≤
      y*(3*W) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_left (hdif.trans (by linarith [(hb q hq).1])) hpos.le
  have hnorm : ‖y • (collar d s).1 (extendPoint q y)‖ ≤
      ‖y • (staticBackground d).1 (extendPoint q y)‖+y*(3*W) := by
    calc
      _ = ‖y • (staticBackground d).1 (extendPoint q y) +
        y • ((collar d s).1 (extendPoint q y)-(staticBackground d).1 (extendPoint q y))‖ := by
          rw [← smul_add]; congr 2; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hdif' _)
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 6*(W+1))).mp hy
  simpa only [dist_zero_left] using (show ‖y • (collar d s).1 (extendPoint q y)‖ < eps by nlinarith)

theorem scaled_frame_connection_zero (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (K : Set BoundaryPoint) (hK : IsCompact K)
    (hz : TendstoUniformlyOn (fun y q => y • (staticBackground d).1 (extendPoint q y))
      (fun _ => 0) (𝓝[>] 0) K) :
    TendstoUniformlyOn (fun y q => y • KWOrdinaryFrameFields.frameRead d s (collar d s).1 (extendPoint q y))
      (fun _ => 0) (𝓝[>] 0) K := by
  obtain ⟨L,hL,W,hW,hb⟩ := compact_direction_spin_bounds d hd s hg K hK
  have hc := scaled_collar_connection_zero d hd s hg K hK hz
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have he := Metric.tendstoUniformlyOn_iff.mp hc (eps/(4*L+1)) (by positivity)
  filter_upwards [he,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with y he hy hy1 q hq
  have hy0 : 0 < y := hy
  have hnorm := (frame_read_norm_bound d s (collar d s).1 (extendPoint q y) y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hb q hq).2 y ⟨hy0.le,hy1.le⟩)
      (by norm_num : (0:ℝ)≤4)) (norm_nonneg _))
  have hsmall : ‖y • (collar d s).1 (extendPoint q y)‖ < eps/(4*L+1) := by
    simpa only [dist_zero_left] using he q hq
  have hh := (lt_div_iff₀ (by positivity : 0 < 4*L+1)).mp hsmall
  simpa only [dist_zero_left] using (show
    ‖y • KWOrdinaryFrameFields.frameRead d s (collar d s).1 (extendPoint q y)‖ < eps by
      nlinarith [norm_nonneg (y • (collar d s).1 (extendPoint q y))])

end KWA3ApproximationOrdinaryLimits
