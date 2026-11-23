import Consumer460
import Bound401
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWRep471
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401 KWFmu370 KWSeam449 KWRep460

theorem chart_limit_eq_rep (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e)
    (F : Point → St)
    (hF : TendstoUniformlyOn (fun n => PhiF k mu (classSeq k mu u hu n)) F atTop (Q0box k))
    (p : Point) (hp : p ∈ Q0box k) :
    F p = rS (p 3) ^ (-mu) • T268 k (rep k u) p := by
  have hv := hval k mu u hu hc p hp.2
  have ht := (hF.tendsto_at hp).const_smul (weight mu p)
  have he : (fun n => lift k (u n) p) =
      fun n => weight mu p • PhiF k mu (classSeq k mu u hu n) p := by
    funext n
    exact lift_weight_PhiF k mu ⟨u n, hu n⟩ hp
  rw [← he] at ht
  have hh := tendsto_nhds_unique hv ht
  rw [KWC388.lift_eq_T268 k (rep k u) hp] at hh
  rw [hh, smul_smul]
  dsimp [weight]
  rw [← Real.rpow_add (rS_pos hp.2.1 hp.2.2), neg_add_cancel, Real.rpow_zero, one_smul]

theorem c0Bound_mono {k : ℕ} {gamma C D : ℝ} {F : Point → St}
    (h : C0Bound k gamma C F) (hCD : C ≤ D) : C0Bound k gamma D F := by
  refine ⟨fun p hp => (h.1 p hp).trans hCD, fun p hp q hq hpq => ?_⟩
  exact (h.2 p hp q hq hpq).trans (mul_le_mul_of_nonneg_right hCD
    (Real.rpow_nonneg (div_nonneg dist_nonneg (rS_pos hp.2.1 hp.2.2).le) _))

theorem rep_mem_HmuG (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) :
    rep k u ∈ HmuG k (1/3) mu := by
  obtain ⟨F, hF, hd, ⟨C, hC, hCF⟩, hD⟩ :=
    chart_limit_bounded _ (classSeq_cauchy k mu u hu hc)
  have he : ∀ p ∈ Q0box k, F p = KWFmu370.hF k mu (rep k u) p :=
    chart_limit_eq_rep k mu u hu hc F hF
  have hev : ∀ p ∈ Q0box k, F =ᶠ[𝓝 p] KWFmu370.hF k mu (rep k u) :=
    fun p hp => Filter.eventuallyEq_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp) he
  have hed : ∀ i : Fin 4, ∀ p ∈ Q0box k,
      rS (p 3) • fderiv ℝ F p (Pi.single i 1) = KWFmu370.hD k mu (rep k u) i p := by
    intro i p hp
    dsimp [KWFmu370.hD]
    rw [(hev p hp).fderiv_eq]
  choose D hD0 hDD using hD
  have hsum : ∀ i : Fin 4, D i ≤ ∑ j : Fin 4, D j :=
    fun i => Finset.single_le_sum (fun j _ => hD0 j) (Finset.mem_univ i)
  change DifferentiableOn ℝ (KWFmu370.hF k mu (rep k u)) (Q0box k) ∧ _
  refine ⟨?_, C + ∑ j : Fin 4, D j, add_nonneg hC (Finset.sum_nonneg fun j _ => hD0 j), ?_, ?_⟩
  · intro p hp
    exact ((hd p hp).differentiableAt ((KWMW268Seam.Q0box_open k).mem_nhds hp)).congr_of_eventuallyEq
      (hev p hp).symm |>.differentiableWithinAt
  · exact c0Bound_mono (C0Bound_congr he hCF) (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hD0 j))
  · intro i
    exact c0Bound_mono (C0Bound_congr (hed i) (hDD i)) ((hsum i).trans (le_add_of_nonneg_left hC))

theorem mem_HmuS_of_cauchy_uncond (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) : rep k u ∈ HmuS k mu :=
  KWRep460.mem_HmuS_of_cauchy k mu u hu hc (rep_mem_HmuG k mu u hu hc)
end KWRep471
