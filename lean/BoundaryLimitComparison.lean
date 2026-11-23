import WeakScalarComparison
import Mathlib.Topology.MetricSpace.Bounded

/-! Bounded-open-domain linear comparison from within-domain boundary upper limits.
No continuous boundary extension, puncture removal or unbounded-domain claim. -/
noncomputable section
open Set
open scoped Topology
namespace KWBoundaryLimitComparison
open KWCoordinateLaplacian KWQuadraticPerturbation

def BoundaryUpperNonpositive (Ω : Set Point) (h : Point → ℝ) : Prop :=
  ∀ q ∈ frontier Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[Ω] q, h p ≤ ε

theorem positive_superlevel_closure_subset (Ω : Set Point) (h : Point → ℝ)
    (hb : BoundaryUpperNonpositive Ω h) (ε : ℝ) (hε : 0 < ε) :
    closure {p | p ∈ Ω ∧ ε ≤ h p} ⊆ Ω := by
  intro q hq
  by_contra hn
  have hqcl : q ∈ closure Ω := closure_mono (fun _ hp => hp.1) hq
  have hqfr : q ∈ frontier Ω := ⟨hqcl, fun hi => hn (interior_subset hi)⟩
  let S := {p | p ∈ Ω ∧ ε ≤ h p}
  haveI : Filter.NeBot (𝓝[S] q) := mem_closure_iff_nhdsWithin_neBot.mp hq
  have hl : ∀ᶠ p in 𝓝[S] q, h p ≤ ε/2 :=
    Filter.Eventually.filter_mono (nhdsWithin_mono q (fun _ hp => hp.1))
      (hb q hqfr (ε/2) (by linarith))
  obtain ⟨p,hp,hpl⟩ := (eventually_mem_nhdsWithin.and hl).exists
  dsimp [S] at hp
  linarith [hp.2]

theorem positive_interior_max (Ω : Set Point) (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (h : Point → ℝ) (hc : ContinuousOn h Ω)
    (hb : BoundaryUpperNonpositive Ω h) (p : Point) (hp : p ∈ Ω) (hpos : 0 < h p) :
    ∃ a ∈ Ω, 0 < h a ∧ IsLocalMax h a := by
  let S := {q | q ∈ Ω ∧ h p / 2 ≤ h q}
  have hsub : closure S ⊆ Ω := positive_superlevel_closure_subset Ω h hb (h p/2) (by linarith)
  have hK : IsCompact (closure S) := (hbounded.subset (fun _ hq => hq.1)).isCompact_closure
  have hpS : p ∈ S := ⟨hp, by linarith⟩
  obtain ⟨a,ha,hm⟩ := hK.exists_isMaxOn ⟨p,subset_closure hpS⟩ (hc.mono hsub)
  have hpa : h p ≤ h a := hm (subset_closure hpS)
  have hmax : IsMaxOn h Ω a := by
    intro q hq
    change h q ≤ h a
    by_cases hs : q ∈ S
    · exact hm (subset_closure hs)
    · have hh : h q < h p/2 := lt_of_not_ge (fun hn => hs ⟨hq,hn⟩)
      linarith
  exact ⟨a,hsub ha,lt_of_lt_of_le hpos hpa,hmax.isLocalMax (hΩ.mem_nhds (hsub ha))⟩

theorem strict_linear_comparison (Ω : Set Point) (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (h c : Point → ℝ)
    (hc : ContinuousOn h Ω) (hr : ∀ p ∈ Ω, SliceRegular h p)
    (hb : BoundaryUpperNonpositive Ω h) (hc0 : ∀ p ∈ Ω, 0 ≤ c p)
    (hineq : ∀ p ∈ Ω, -laplacian h p + c p * h p < 0) :
    ∀ p ∈ Ω, h p ≤ 0 := by
  intro p hp
  by_contra hn
  obtain ⟨a,ha,hapos,hmax⟩ := positive_interior_max Ω hΩ hbounded h hc hb p hp (lt_of_not_ge hn)
  have hl := laplacian_nonpos h a hmax (hr a ha)
  have hz := mul_nonneg (hc0 a ha) hapos.le
  linarith [hineq a ha]

theorem weak_linear_comparison (Ω : Set Point) (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (h c : Point → ℝ)
    (hc : ContinuousOn h Ω) (hr : ∀ p ∈ Ω, SliceRegular h p)
    (hb : BoundaryUpperNonpositive Ω h) (hc0 : ∀ p ∈ Ω, 0 ≤ c p)
    (hineq : ∀ p ∈ Ω, -laplacian h p + c p * h p ≤ 0) :
    ∀ p ∈ Ω, h p ≤ 0 := by
  obtain ⟨C,hC⟩ := compact_normSq_bound (closure Ω) hbounded.isCompact_closure
  have hpsi : ∀ p ∈ Ω, 0 ≤ psi C p := fun p hp =>
    psi_nonnegative_on (closure Ω) C hC p (subset_closure hp)
  have hpert : ∀ ε : ℝ, 0 < ε → ∀ p ∈ Ω, h p ≤ ε * psi C p := by
    intro ε hε
    have hbound : BoundaryUpperNonpositive Ω (fun p => h p - ε*psi C p) := by
      intro q hq δ hδ
      filter_upwards [hb q hq δ hδ, eventually_mem_nhdsWithin] with p hp hpΩ
      exact le_trans (sub_le_self _ (mul_nonneg hε.le (hpsi p hpΩ))) hp
    have hstrict : ∀ p ∈ Ω, -laplacian (fun p => h p - ε*psi C p) p +
        c p * (h p - ε*psi C p) < 0 := by
      intro p hp
      rw [laplacian_sub (hr p hp) (scaled_regular C ε p), scaled_laplacian]
      have hz := mul_nonneg (hc0 p hp) (mul_nonneg hε.le (hpsi p hp))
      nlinarith [hineq p hp]
    have hle := strict_linear_comparison Ω hΩ hbounded (fun p => h p-ε*psi C p) c
      (hc.sub (scaled_continuous C ε).continuousOn)
      (fun p hp => sliceRegular_sub (hr p hp) (scaled_regular C ε p)) hbound hc0 hstrict
    exact fun p hp => sub_nonpos.mp (hle p hp)
  intro p hp
  by_contra hn
  have hd : 0 < h p := lt_of_not_ge hn
  have hden : 0 < 2*(psi C p+1) := by linarith [hpsi p hp]
  let ε := h p/(2*(psi C p+1))
  have hε : 0 < ε := div_pos hd hden
  have heq : ε*(2*(psi C p+1)) = h p := div_mul_cancel₀ _ (ne_of_gt hden)
  have hle := hpert ε hε p hp
  nlinarith

end KWBoundaryLimitComparison
