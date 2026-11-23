import Bounds460
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWRep460
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401 KWFmu370 KWSeam449

theorem slab_limit_data_rep (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) :
    KWSeam422C.SlabLimitData k u (rep k u) :=
  KWSeam435S.slab_limit_data_of_offseam k mu u (rep k u) hu
    (offseam_of_cauchy k mu u hu (classSeq_cauchy k mu u hu hc)) (hval k mu u hu hc)

theorem slab_limit_data_of_cauchy (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) :
    ∃ v : MState k, KWSeam422C.SlabLimitData k u v :=
  ⟨rep k u, slab_limit_data_rep k mu u hu hc⟩

theorem mem_HmuS_of_cauchy (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e)
    (hG : rep k u ∈ HmuG k (1/3) mu) : rep k u ∈ HmuS k mu :=
  KWSeam435S.mem_HmuS_of_offseam k mu u (rep k u) hu
    (offseam_of_cauchy k mu u hu (classSeq_cauchy k mu u hu hc)) (hval k mu u hu hc) hG
end KWRep460