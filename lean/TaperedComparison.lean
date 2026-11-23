import TaperedBarrier

/-! Comparison on the actual tapered collar, including its bottom rim.
The unknown scalar's equation and bottom trace are explicit. The barrier's
regularity and top value are proved from its actual formula. -/
noncomputable section
namespace KWTaperedComparison
open KWCoordinateLaplacian KWBoundaryLimitComparison KWTaperedDomain
open Filter Set
open scoped Topology

private theorem amplitude_nonnegative (M c beta : ℝ) (hM : 0≤M) (hc : 0<c) :
    0 ≤ M/c^beta := div_nonneg hM (Real.rpow_nonneg hc.le _)

theorem barrier_top (r x0 w0 c M beta : ℝ) (hc : 0<c) (p : Point)
    (hy : 0<p.2.2) (he : 0<ell r x0 w0 p) (ht : p.2.2=c*ell r x0 w0 p) :
    KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta p = M := by
  rw [KWTaperedBarrier.quotient_eq x0 w0 r (M/c^beta) beta p hy he,ht]
  rw [mul_div_cancel_right₀ _ (ne_of_gt he)]
  exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hc beta))

private theorem boundary_upper (r x0 w0 c M beta : ℝ) (hc : 0<c) (hM : 0≤M)
    (V : Point → ℝ)
    (hbound : ∀p∈domain r x0 w0 c, V p≤M)
    (hbottom : ∀q : Point, q.2.2=0 → 0≤ell r x0 w0 q →
      Tendsto V (𝓝[domain r x0 w0 c] q) (𝓝 0)) :
    BoundaryUpperNonpositive (domain r x0 w0 c)
      (fun p => V p-KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta p) := by
  intro q hq epsilon hepsilon
  rcases frontier_cases r x0 w0 c hc q hq with ⟨hy,he⟩ | ⟨hy,he,ht⟩
  · have hs := (hbottom q hy he).eventually (eventually_lt_nhds hepsilon)
    filter_upwards [hs,eventually_mem_nhdsWithin] with p hp hpΩ
    have hB := KWTaperedBarrier.barrier_nonnegative x0 w0 r (M/c^beta) beta p
      (amplitude_nonnegative M c beta hM hc) hpΩ.2.1 hpΩ.1
    exact (sub_le_self _ hB).trans hp.le
  · have hcont := KWTaperedBarrier.continuousAt_barrier x0 w0 r (M/c^beta) beta q hy he
    have hvalue := barrier_top r x0 w0 c M beta hc q hy he ht
    have hs : ∀ᶠ p in 𝓝[domain r x0 w0 c] q,
        M-epsilon < KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta p := by
      have hh : M-epsilon < KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta q := by
        rw [hvalue]
        linarith
      exact (hcont.tendsto.eventually (eventually_gt_nhds hh)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hs,eventually_mem_nhdsWithin] with p hp hpΩ
    linarith [hbound p hpΩ]

private theorem upper_comparison (r x0 w0 c M beta : ℝ) (hr : 0<r) (hc : 0<c)
    (hM : 0≤M) (V Q : Point → ℝ)
    (hcont : ContinuousOn V (domain r x0 w0 c))
    (hreg : ∀p∈domain r x0 w0 c, SliceRegular V p)
    (hbound : ∀p∈domain r x0 w0 c, V p≤M)
    (hbottom : ∀q : Point, q.2.2=0 → 0≤ell r x0 w0 q →
      Tendsto V (𝓝[domain r x0 w0 c] q) (𝓝 0))
    (hQ : ∀p∈domain r x0 w0 c, 0≤Q p)
    (hEq : ∀p∈domain r x0 w0 c, -laplacian V p+Q p*V p=0)
    (hB : ∀p∈domain r x0 w0 c,
      0≤ -laplacian (KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta) p+
        Q p*KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta p) :
    ∀p∈domain r x0 w0 c, V p≤KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta p := by
  let B := KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta
  have hBc : ContinuousOn B (domain r x0 w0 c) := by
    intro p hp
    exact (KWTaperedBarrier.continuousAt_barrier x0 w0 r (M/c^beta) beta p hp.2.1 hp.1).continuousWithinAt
  have hBr : ∀p∈domain r x0 w0 c, SliceRegular B p := by
    intro p hp
    exact (KWTaperedBarrier.regular_laplacian x0 w0 r (M/c^beta) beta p hr hp.2.1 hp.1).1
  have hle := weak_linear_comparison (domain r x0 w0 c) (isOpen_domain r x0 w0 c)
    (bounded_domain r x0 w0 c hr hc) (fun p => V p-B p) Q (hcont.sub hBc)
    (fun p hp => sliceRegular_sub (hreg p hp) (hBr p hp))
    (boundary_upper r x0 w0 c M beta hc hM V hbound hbottom) hQ (by
      intro p hp
      rw [laplacian_sub (hreg p hp) (hBr p hp)]
      have he := hEq p hp
      have hb := hB p hp
      change 0≤ -laplacian B p+Q p*B p at hb
      dsimp only
      nlinarith)
  exact fun p hp => sub_nonpos.mp (hle p hp)

/-- The puncture-free but nonsmooth tapered comparison has no missing rim
trace and needs only a nonnegative zero-order coefficient. -/
theorem comparison (r x0 w0 c M beta : ℝ) (hr : 0<r) (hc : 0<c) (hM : 0≤M)
    (V Q : Point → ℝ) (hcont : ContinuousOn V (domain r x0 w0 c))
    (hreg : ∀p∈domain r x0 w0 c, SliceRegular V p)
    (hbound : ∀p∈domain r x0 w0 c, |V p|≤M)
    (hbottom : ∀q : Point, q.2.2=0 → 0≤ell r x0 w0 q →
      Tendsto V (𝓝[domain r x0 w0 c] q) (𝓝 0))
    (hQ : ∀p∈domain r x0 w0 c, 0≤Q p)
    (hEq : ∀p∈domain r x0 w0 c, -laplacian V p+Q p*V p=0)
    (hB : ∀p∈domain r x0 w0 c,
      0≤ -laplacian (KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta) p+
        Q p*KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta p) :
    ∀p∈domain r x0 w0 c, |V p|≤KWTaperedBarrier.barrier x0 w0 r (M/c^beta) beta p := by
  have hu := upper_comparison r x0 w0 c M beta hr hc hM V Q hcont hreg
    (fun p hp => (le_abs_self _).trans (hbound p hp)) hbottom hQ hEq hB
  have hz (p : Point) (hp : p∈domain r x0 w0 c) :
      SliceRegular (fun _ : Point => (0:ℝ)) p := by
    simpa only [sub_self] using sliceRegular_sub (hreg p hp) (hreg p hp)
  have hnreg : ∀p∈domain r x0 w0 c, SliceRegular (fun p => -V p) p := by
    intro p hp
    simpa only [zero_sub] using sliceRegular_sub (hz p hp) (hreg p hp)
  have hnEq : ∀p∈domain r x0 w0 c,
      -laplacian (fun p => -V p) p+Q p*(-V p)=0 := by
    intro p hp
    have he := laplacian_sub (hz p hp) (hreg p hp)
    simp only [zero_sub] at he
    have hc0 : laplacian (fun _ : Point => (0:ℝ)) p=0 := by
      simpa only [sub_self] using laplacian_sub (hreg p hp) (hreg p hp)
    rw [he,hc0]
    nlinarith [hEq p hp]
  have hl := upper_comparison r x0 w0 c M beta hr hc hM (fun p => -V p) Q hcont.neg hnreg
    (fun p hp => (neg_le_abs _).trans (hbound p hp))
    (fun q hy he => by simpa using (hbottom q hy he).neg) hQ hnEq hB
  intro p hp
  exact abs_le.mpr ⟨by linarith [hl p hp],hu p hp⟩

end KWTaperedComparison
