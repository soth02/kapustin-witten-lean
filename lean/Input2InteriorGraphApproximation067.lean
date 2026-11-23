import Input2InteriorNormalizedKernels062
import Input2InteriorZeroExtensionL2060
import Input2ShrinkingKernelL2Approximation064
import Input2WholePotentialErrorLimit067
import Input2ActualMollifiedAction066
import Input2FullVolumeLimitToCarrier067
import Input2InteriorConvolutionTests061
import Adapter644R277
import Mathlib.Topology.Algebra.Module.Basic
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ContDiff Pointwise ComplexInnerProductSpace
namespace Input2InteriorGraphApproximation067
open KWSeamm280 KWSzaHtail258

theorem compact_interior_graph_approximation
    (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : X3 | 0 < x 2})
    (hu : ∀ᵐ x ∂muX, x ∉ K →
      ((u : Carrier muX) : X3 → CValue) x = 0) :
    (∃ t : ℕ → (KWHx644.T_d d hs).domain,
      Tendsto (fun n => (t n : Carrier muX)) atTop
        (𝓝 (u : Carrier muX)) ∧
      Tendsto (fun n => KWHx644.T_d d hs (t n)) atTop
        (𝓝 (LinearPMap.adjoint (KWHx644.T_d d hs) u))) ∧
    ((u : Carrier muX), LinearPMap.adjoint (KWHx644.T_d d hs) u) ∈
      (KWHx644.T_d d hs).graph.topologicalClosure := by
  classical
  set Omega : Set X3 := {x : X3 | 0 < x 2} with hOmega_def
  have hOm : MeasurableSet Omega :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  have hmuX : muX = (volume : Measure X3).restrict Omega := by
    unfold muX; rfl
  -- Step 1: kernels (accepted 527) and radii eps n = r/(n+1).
  obtain ⟨r, hr, -, hLpos, hlim0, rho, hrho⟩ :=
    Input2InteriorNormalizedKernels062.normalized_interior_kernels K hK hKpos
  set eps : ℕ → ℝ := fun n => r / ((n : ℝ) + 1) with heps_def
  have heps : ∀ n, 0 < eps n := fun n => div_pos hr (by positivity)
  have hepsr : ∀ n, eps n ≤ r := fun n =>
    div_le_self hr.le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hrhos : ∀ n, tsupport (rho n) ⊆ Metric.closedBall (0 : X3) (eps n) :=
    fun n => (hrho n).2.2.2.2.2.1.le
  have hpos : ∀ n, K + tsupport (rho n) ⊆ Omega :=
    fun n => (hrho n).2.2.2.2.2.2.trans hLpos
  -- Zero extensions (accepted 503).
  set u0 : X3 → CValue := Omega.indicator ((u : Carrier muX) : X3 → CValue) with hu0_def
  set f0 : X3 → CValue := Omega.indicator ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue) with hf0_def
  have hu0 : MemLp u0 2 (volume : Measure X3) :=
    Input2InteriorZeroExtensionL2060.zero_extend_memLp (u : Carrier muX)
  have hf0 : MemLp f0 2 (volume : Measure X3) :=
    Input2InteriorZeroExtensionL2060.zero_extend_memLp (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX)
  -- Transfer the muX-a.e. support of u to a full-volume support of u0.
  have hu0K : ∀ᵐ x ∂(volume : Measure X3), x ∉ K → u0 x = 0 := by
    have h1 : ∀ᵐ x ∂(volume : Measure X3), x ∈ Omega →
        (x ∉ K → ((u : Carrier muX) : X3 → CValue) x = 0) := by
      rw [← ae_restrict_iff' hOm, ← hmuX]; exact hu
    filter_upwards [h1] with x hx hxK
    by_cases hxO : x ∈ Omega
    · rw [hu0_def, Set.indicator_of_mem hxO]; exact hx hxO hxK
    · rw [hu0_def, Set.indicator_of_not_mem hxO]
  -- Mollified tests (accepted 485).
  set v : ℕ → X3 → CValue :=
    fun n x => ∫ y, rho n y • u0 (x - y) ∂(volume : Measure X3) with hv_def
  have hvtest : ∀ n, KWHx608.Test603 (v n) := fun n =>
    (Input2InteriorConvolutionTests061.convolution_test603_of_essential_support
      u0 hu0 K hK hu0K (rho n) (hrho n).1 (hrho n).2.1 (hpos n)).1
  let vt : ℕ → KWHx612.testSpace := fun n => ⟨v n, hvtest n⟩
  let t : ℕ → (KWHx644.T_d d hs).domain := fun n => KWHx644.testEquiv (vt n)
  -- Raw input limit (accepted 538) and its carrier form (accepted 526).
  have hAIu := Input2ShrinkingKernelL2Approximation064.shrinking_kernel_l2_approximation
    u0 hu0 eps heps hlim0 rho (fun n => (hrho n).1) (fun n => (hrho n).2.1)
    (fun n => (hrho n).2.2.1) (fun n => (hrho n).2.2.2.1) (fun n => (hrho n).2.2.2.2.1)
    hrhos
  obtain ⟨hvX, hu0X, hinlim⟩ :=
    Input2FullVolumeLimitToCarrier067.full_volume_limit_to_carrier v u0 hAIu.1 hu0 hAIu.2
  have hu0_eq : hu0X.toLp u0 = (u : Carrier muX) := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp hu0X).trans ?_
    have hm : ∀ᵐ x ∂muX, x ∈ Omega := by rw [hmuX]; exact ae_restrict_mem hOm
    filter_upwards [hm] with x hx
    rw [hu0_def, Set.indicator_of_mem hx]
  have ht_eq : ∀ n, (t n : Carrier muX) = (hvX n).toLp (v n) := fun n => rfl
  have hin : Tendsto (fun n => (t n : Carrier muX)) atTop (𝓝 (u : Carrier muX)) := by
    rw [← hu0_eq]; simpa only [ht_eq] using hinlim
  -- Raw output pieces: potential error (accepted 540) and output mollification (538).
  have hERR := Input2WholePotentialErrorLimit067.whole_potential_error_tendsto
    d hs (u : Carrier muX) K hK hKpos hu r hr hLpos eps heps hepsr hlim0 rho
    (fun n => (hrho n).1) (fun n => (hrho n).2.1) (fun n => (hrho n).2.2.1)
    (fun n => (hrho n).2.2.2.1) (fun n => (hrho n).2.2.2.2.1) hrhos
  have hAIf := Input2ShrinkingKernelL2Approximation064.shrinking_kernel_l2_approximation
    f0 hf0 eps heps hlim0 rho (fun n => (hrho n).1) (fun n => (hrho n).2.1)
    (fun n => (hrho n).2.2.1) (fun n => (hrho n).2.2.2.1) (fun n => (hrho n).2.2.2.2.1)
    hrhos
  set w0 : X3 → CValue := Omega.indicator
    (fun q => KWPairConsumer330.potential d q (((u : Carrier muX) : X3 → CValue) q))
    with hw0_def
  set Qf : ℕ → X3 → CValue :=
    fun n x => ∫ y, rho n y • f0 (x - y) ∂(volume : Measure X3) with hQf_def
  set e : ℕ → X3 → CValue := fun n x =>
    KWPairConsumer330.potential d x (v n x) -
      ∫ y, rho n y • w0 (x - y) ∂(volume : Measure X3) with he_def
  have he_mem : ∀ n, MemLp (e n) 2 (volume : Measure X3) := hERR.1
  have he_lim : Tendsto (fun n => eLpNorm (e n) 2 (volume : Measure X3))
      atTop (𝓝 (0 : ENNReal)) := hERR.2
  have hQ_mem : ∀ n, MemLp (Qf n) 2 (volume : Measure X3) := hAIf.1
  have hQ_lim : Tendsto (fun n => eLpNorm (fun x => Qf n x - f0 x) 2
      (volume : Measure X3)) atTop (𝓝 (0 : ENNReal)) := hAIf.2
  -- Action identity (accepted 536 child scope) at every point.
  have hact : ∀ n, KWHx608.action603 d (v n) = fun x => Qf n x + e n x := fun n =>
    funext fun x => Input2ActualMollifiedAction066.mollified_actual_action
      d hs u K hK hKpos hu (rho n) (hrho n).1 (hrho n).2.1 (hpos n) x
  set av : ℕ → X3 → CValue := fun n => KWHx608.action603 d (v n) with hav_def
  have hav_mem : ∀ n, MemLp (av n) 2 (volume : Measure X3) := fun n => by
    simp only [hav_def, hact n]; exact (hQ_mem n).add (he_mem n)
  -- Triangle inequality on full volume, BEFORE restriction.
  have hav_lim : Tendsto (fun n => eLpNorm (fun x => av n x - f0 x) 2
      (volume : Measure X3)) atTop (𝓝 (0 : ENNReal)) := by
    have hsum : Tendsto (fun n => eLpNorm (fun x => Qf n x - f0 x) 2
        (volume : Measure X3) + eLpNorm (e n) 2 (volume : Measure X3))
        atTop (𝓝 (0 : ENNReal)) := by
      simpa using hQ_lim.add he_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => zero_le _) (fun n => ?_)
    have hfun : (fun x => av n x - f0 x) = (fun x => Qf n x - f0 x) + e n := by
      funext x; simp only [hav_def, hact n, Pi.add_apply]; abel
    rw [hfun]
    exact eLpNorm_add_le (((hQ_mem n).sub hf0).aestronglyMeasurable)
      (he_mem n).aestronglyMeasurable (by norm_num)
  obtain ⟨havX, hf0X, houtlim⟩ :=
    Input2FullVolumeLimitToCarrier067.full_volume_limit_to_carrier av f0 hav_mem hf0 hav_lim
  have hf0_eq : hf0X.toLp f0 = (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp hf0X).trans ?_
    have hm : ∀ᵐ x ∂muX, x ∈ Omega := by rw [hmuX]; exact ae_restrict_mem hOm
    filter_upwards [hm] with x hx
    rw [hf0_def, Set.indicator_of_mem hx]
  have hTt_eq : ∀ n, KWHx644.T_d d hs (t n) = (havX n).toLp (av n) := fun n => by
    apply Lp.ext
    exact (KWHx644.T_d_rep d hs (vt n)).trans (MemLp.coeFn_toLp (havX n)).symm
  have hout : Tendsto (fun n => KWHx644.T_d d hs (t n)) atTop (𝓝 (LinearPMap.adjoint (KWHx644.T_d d hs) u)) := by
    rw [← hf0_eq]; simpa only [hTt_eq] using houtlim
  refine ⟨⟨t, hin, hout⟩, ?_⟩
  -- Graph closure: every pair lies in graph T; pass to the limit.
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto (hin.prodMk_nhds hout)
    (Eventually.of_forall fun n => LinearPMap.mem_graph (KWHx644.T_d d hs) (t n))

end Input2InteriorGraphApproximation067
