import Bridge435
import Ident401
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWSeam449
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWFmu370

noncomputable def classSeq (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu) : ℕ → HmuQ k mu :=
  fun n => mkH k mu ⟨u n, hu n⟩

theorem classSeq_cauchy (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) :
    CauchySeq (classSeq k mu u hu) := by
  rw [Metric.cauchySeq_iff]
  intro e he
  obtain ⟨N, hN⟩ := hc e he
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  change ‖mkH k mu ⟨u m, hu m⟩ - mkH k mu ⟨u n, hu n⟩‖ < e
  rw [← map_sub, norm_mkH]
  exact hN m hm n hn
end KWSeam449

