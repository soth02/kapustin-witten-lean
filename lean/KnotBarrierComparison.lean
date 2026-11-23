import KnotBarrierDomain

/-! The linear height barrier on the full punctured half-ball. The existing
finite-puncture theorem supplies the positive harmonic pole regularizer;
the coefficient is permitted to vanish on the polar axis. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotBarrierComparison
open KWCoordinateLaplacian KWKnotBarrierDomain KWFinitePunctureComparison
open Set Filter
open scoped Topology

def heightBarrier (C r : ℝ) (p : Point) : ℝ := C*p.2.2/r

theorem height_barrier_regular (C r : ℝ) (p : Point) :
    SliceRegular (heightBarrier C r) p ∧ laplacian (heightBarrier C r) p = 0 := by
  have hx : SliceRegular1 (fun _ : ℝ => C*p.2.2/r) p.1 :=
    sliceRegular1_of_jets _ (fun _ => 0) _ 0
      (Eventually.of_forall (fun t => hasDerivAt_const t _)) (hasDerivAt_const _ 0)
  have hw : SliceRegular1 (fun _ : ℝ => C*p.2.2/r) p.2.1 :=
    sliceRegular1_of_jets _ (fun _ => 0) _ 0
      (Eventually.of_forall (fun t => hasDerivAt_const t _)) (hasDerivAt_const _ 0)
  have hy : SliceRegular1 (fun t : ℝ => C*t/r) p.2.2 :=
    sliceRegular1_of_jets _ (fun _ => C/r) _ 0
      (Eventually.of_forall (fun t => by simpa using ((hasDerivAt_id t).const_mul C).div_const r))
      (hasDerivAt_const _ (C/r))
  refine ⟨⟨hx,hw,hy⟩,?_⟩
  have hd : deriv (fun t : ℝ => C*t/r) = (fun _ => C/r) := by
    funext t
    simpa using (((hasDerivAt_id t).const_mul C).div_const r).deriv
  change deriv (deriv (fun _ : ℝ => C*p.2.2/r)) p.1 +
    deriv (deriv (fun _ : ℝ => C*p.2.2/r)) p.2.1 +
    deriv (deriv (fun t : ℝ => C*t/r)) p.2.2 = 0
  rw [hd]
  simp

theorem height_barrier_continuous (C r : ℝ) : Continuous (heightBarrier C r) := by
  unfold heightBarrier
  fun_prop

theorem punctured_height_comparison (x r C K : ℝ) (hr : 0 < r) (hC : 0 ≤ C)
    (h c : Point → ℝ)
    (hbound : ∀ p ∈ halfBall x r, |h p| ≤ K)
    (hcont : ContinuousOn h (halfBall x r))
    (hreg : ∀ p ∈ halfBall x r, SliceRegular h p)
    (hc : ∀ p ∈ halfBall x r, 0 ≤ c p)
    (hpde : ∀ p ∈ halfBall x r, -laplacian h p+c p*h p = 0)
    (hbottom : ∀ p ∈ frontier (halfBall x r), p.2.2 = 0 → p ≠ origin x →
      Tendsto h (𝓝[halfBall x r] p) (𝓝 0))
    (houter : ∀ p ∈ frontier (halfBall x r), 0 < p.2.2 →
      ContinuousAt h p ∧ |h p| ≤ heightBarrier C r p) :
    ∀ p ∈ halfBall x r, |h p| ≤ heightBarrier C r p := by
  have hheight (p : Point) (hp : p ∈ halfBall x r) : 0 ≤ heightBarrier C r p := by
    exact div_nonneg (mul_nonneg hC hp.1.le) hr.le
  have hsigned (s : ℝ) (hs : |s| = 1) : ∀ p ∈ halfBall x r,
      s*h p-heightBarrier C r p ≤ 0 := by
    have hscaled (p : Point) (hp : p ∈ halfBall x r) := scaled_regular_laplacian h p s (hreg p hp)
    apply finite_puncture_comparison (halfBall x r) (halfBall_open x r)
      (halfBall_bounded x r hr) {origin x}
      (by intro q hq; simp only [Finset.mem_singleton] at hq; subst q; exact origin_frontier x r hr)
      (fun p => s*h p-heightBarrier C r p) c K
    · intro p hp
      calc
        s*h p-heightBarrier C r p ≤ s*h p := sub_le_self _ (hheight p hp)
        _ ≤ |s*h p| := le_abs_self _
        _ = |h p| := by rw [abs_mul,hs,one_mul]
        _ ≤ K := hbound p hp
    · exact (continuousOn_const.mul hcont).sub (height_barrier_continuous C r).continuousOn
    · intro p hp
      exact sliceRegular_sub (hscaled p hp).1 (height_barrier_regular C r p).1
    · exact hc
    · intro p hp
      rw [laplacian_sub (hscaled p hp).1 (height_barrier_regular C r p).1,
        (hscaled p hp).2,(height_barrier_regular C r p).2]
      have hn := mul_nonneg (hc p hp) (hheight p hp)
      calc
        _ = s*(-laplacian h p+c p*h p)-c p*heightBarrier C r p := by ring
        _ ≤ 0 := by rw [hpde p hp]; linarith
    · intro q hq hqF delta hdelta
      have hqne : q ≠ origin x := by simpa using hqF
      have hqheight := (frontier_facts x r q hq).1
      by_cases hy : q.2.2 = 0
      · have ht := (hbottom q hq hy hqne).abs
        have he : ∀ᶠ p in 𝓝[halfBall x r] q, |h p| < delta :=
          ht.eventually (by simpa using eventually_lt_nhds hdelta)
        filter_upwards [he,eventually_mem_nhdsWithin] with p hp hpΩ
        have hsle : s*h p ≤ |h p| := by
          calc s*h p ≤ |s*h p| := le_abs_self _
            _ = |h p| := by rw [abs_mul,hs,one_mul]
        linarith [hheight p hpΩ]
      · have hyp : 0 < q.2.2 := lt_of_le_of_ne hqheight (Ne.symm hy)
        obtain ⟨hqc,hqo⟩ := houter q hq hyp
        have hle : s*h q-heightBarrier C r q ≤ 0 := by
          have habs : s*h q ≤ |h q| := by
            calc s*h q ≤ |s*h q| := le_abs_self _
              _ = |h q| := by rw [abs_mul,hs,one_mul]
          linarith
        have ht := (((continuousAt_const (y := s)).mul hqc).sub
          (height_barrier_continuous C r).continuousAt).tendsto
        have he : ∀ᶠ p in 𝓝 q, s*h p-heightBarrier C r p < delta :=
          ht.eventually (eventually_lt_nhds (lt_of_le_of_lt hle hdelta))
        exact (he.filter_mono nhdsWithin_le_nhds).mono (fun _ hp => hp.le)
  intro p hp
  have hplus := hsigned 1 (by norm_num) p hp
  have hminus := hsigned (-1) (by norm_num) p hp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end KWKnotBarrierComparison
