import Res476
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWHmu476
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401 KWFmu370 KWRep460 KWRep471

theorem quotient_limit (k : ℕ) (mu : ℝ) (x : ℕ → HmuQ k mu) (hx : CauchySeq x) :
    ∃ y, Tendsto x atTop (𝓝 y) := by
  choose v hv using fun n => mkH_surj (x n)
  let u : ℕ → MState k := fun n => v n
  have hu : ∀ n, u n ∈ HmuS k mu := fun n => (v n).2
  have hgap : ∀ m n, hmuNorm k (1/3) mu (u m-u n) = dist (x m) (x n) := by
    intro m n
    rw [dist_eq_norm, ← hv m, ← hv n, ← map_sub, norm_mkH]
    rfl
  have hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m-u n) < e := by
    simpa only [hgap] using Metric.cauchySeq_iff.1 hx
  let w : HmuSub k mu := ⟨rep k u, mem_HmuS_of_cauchy_uncond k mu u hu hc⟩
  refine ⟨mkH k mu w, ?_⟩
  have he : ∀ n, dist (x n) (mkH k mu w) = hmuNorm k (1/3) mu (u n-rep k u) := by
    intro n
    rw [dist_eq_norm, ← hv n, ← map_sub, norm_mkH]
    rfl
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [he] using res1 k mu u hu hc

theorem hmuQ_complete (k : ℕ) (mu : ℝ) : CompleteSpace (HmuQ k mu) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun n => (1/2 : ℝ)^n) (fun n => pow_pos (by norm_num) n) ?_
  intro x hx
  apply quotient_limit k mu x
  rw [Metric.cauchySeq_iff]
  intro e he
  have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  exact ⟨N, fun m hm n hn => (hx N m n hm hn).trans (hN N le_rfl)⟩

instance instCompleteSpaceHmuQ (k : ℕ) (mu : ℝ) : CompleteSpace (HmuQ k mu) :=
  hmuQ_complete k mu

theorem hmuQBanach (k : ℕ) (mu : ℝ) : HmuQBanach k mu := hmuQ_complete k mu

theorem scope_all_mu (k : ℕ) (mu : ℝ) : ∃ v ∈ HmuS k mu, 0 < hmuNorm k (1/3) mu v :=
  ⟨vH k mu, vH_in_HmuS k mu, hmuNorm_vH_pos k mu⟩
end KWHmu476
