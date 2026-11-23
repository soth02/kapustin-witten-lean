import HmuG471
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWHmu476
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401 KWFmu370 KWSeam449 KWRep460 KWRep471

theorem chart_rep_limits (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) :
    (∀ p ∈ Q0box k, Tendsto (fun n => hF k mu (u n) p) atTop (𝓝 (hF k mu (rep k u) p))) ∧
    (∀ i : Fin 4, ∀ p ∈ Q0box k, Tendsto (fun n => hD k mu (u n) i p) atTop (𝓝 (hD k mu (rep k u) i p))) := by
  obtain ⟨F, hF, hd, hD⟩ := chart_limit_full _ (classSeq_cauchy k mu u hu hc)
  have he : ∀ p ∈ Q0box k, F p = KWFmu370.hF k mu (rep k u) p :=
    chart_limit_eq_rep k mu u hu hc F hF
  have hed : ∀ i : Fin 4, ∀ p ∈ Q0box k,
      rS (p 3) • fderiv ℝ F p (Pi.single i 1) = KWFmu370.hD k mu (rep k u) i p := by
    intro i p hp
    have hev : F =ᶠ[𝓝 p] KWFmu370.hF k mu (rep k u) :=
      Filter.eventuallyEq_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp) he
    dsimp [KWFmu370.hD]
    rw [hev.fderiv_eq]
  constructor
  · intro p hp
    simpa only [he p hp] using hF.tendsto_at hp
  · intro i p hp
    simpa only [hed i p hp] using (hD i).tendsto_at hp

theorem c0_limit_gap {k : ℕ} {mu : ℝ}
    (Phi : HmuQ k mu → Point → St)
    (hsub : ∀ x y, ∀ p ∈ Q0box k, Phi x p - Phi y p = Phi (x-y) p)
    (hb : ∀ x, ∀ p ∈ Q0box k, ‖Phi x p‖ ≤ ‖x‖)
    (hh : ∀ x p q, (p,q) ∈ PairS k →
      ‖Phi x p - Phi x q‖ ≤ ‖x‖ * (dist p q / rS (p 3)) ^ (1/3 : ℝ))
    (x : ℕ → HmuQ k mu) (y : HmuQ k mu)
    (hy : ∀ p ∈ Q0box k, Tendsto (fun n => Phi (x n) p) atTop (𝓝 (Phi y p)))
    (e : ℝ) (he : 0 ≤ e) (N : ℕ)
    (hc : ∀ m ≥ N, ∀ n ≥ N, ‖x m - x n‖ < e)
    (n : ℕ) (hn : N ≤ n) : C0Bound k (1/3) e (Phi (x n - y)) := by
  have ht : ∀ p ∈ Q0box k, Tendsto (fun m => Phi (x n - x m) p) atTop (𝓝 (Phi (x n-y) p)) := by
    intro p hp
    simpa only [hsub _ _ p hp] using (hy p hp).const_sub (Phi (x n) p)
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · apply le_of_tendsto (ht p hp).norm
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hb _ p hp).trans (hc n hn m hm).le
  · apply le_of_tendsto ((ht p hp).sub (ht q hq)).norm
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hh _ p q ⟨hp,hq,hpq⟩).trans (mul_le_mul_of_nonneg_right (hc n hn m hm).le
      (Real.rpow_nonneg (div_nonneg dist_nonneg (rS_pos hp.2.1 hp.2.2).le) _))

theorem res1 (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e) :
    Tendsto (fun n => hmuNorm k (1/3) mu (u n - rep k u)) atTop (𝓝 0) := by
  let x := classSeq k mu u hu
  let v : HmuSub k mu := ⟨rep k u, mem_HmuS_of_cauchy_uncond k mu u hu hc⟩
  let y := mkH k mu v
  obtain ⟨hF, hD⟩ := chart_rep_limits k mu u hu hc
  have hn : ∀ n, ‖x n - y‖ = hmuNorm k (1/3) mu (u n - rep k u) := by
    intro n
    change ‖mkH k mu ⟨u n, hu n⟩ - mkH k mu v‖ = _
    rw [← map_sub, norm_mkH]
    rfl
  have hgap : ∀ m n, ‖x m - x n‖ = hmuNorm k (1/3) mu (u m - u n) := by
    intro m n
    change ‖mkH k mu ⟨u m, hu m⟩ - mkH k mu ⟨u n, hu n⟩‖ = _
    rw [← map_sub, norm_mkH]
    rfl
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨N, hN⟩ := hc (e/11) (by positivity)
  have hNe : ∀ m ≥ N, ∀ n ≥ N, ‖x m-x n‖ < e/11 := by
    intro m hm n hn
    rw [hgap]
    exact hN m hm n hn
  refine ⟨N, fun n hnN => ?_⟩
  have bF := c0_limit_gap (PhiF k mu) (fun x y p _ => PhiF_sub x y p)
    (fun x p hp => PhiF_le x hp) (fun x p q hpq => PhiF_pair_le x hpq)
    x y hF (e/11) (by positivity) N hNe n hnN
  have bD := fun i : Fin 4 => c0_limit_gap (PhiD k mu i) (fun x y p hp => PhiD_sub i x y hp)
    (fun x p hp => PhiD_le i x hp) (fun x p q hpq => PhiD_pair_le i x hpq)
    x y (hD i) (e/11) (by positivity) N hNe n hnN
  have cF : c0Norm k (1/3) (PhiF k mu (x n-y)) ≤ 2*(e/11) := by
    exact (add_le_add (supQ_le (by positivity) bF) (holQ_le (by positivity) bF)).trans_eq (by ring)
  have cD : ∀ i : Fin 4, c0Norm k (1/3) (PhiD k mu i (x n-y)) ≤ 2*(e/11) := by
    intro i
    exact (add_le_add (supQ_le (by positivity) (bD i)) (holQ_le (by positivity) (bD i))).trans_eq (by ring)
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => cD i)
  have hb : ‖x n-y‖ ≤ 10*(e/11) := by
    change c0Norm k (1/3) (PhiF k mu (x n-y)) + ∑ i : Fin 4, c0Norm k (1/3) (PhiD k mu i (x n-y)) ≤ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmuNorm_nonneg _ _ _ _), ← hn]
  linarith
end KWHmu476
