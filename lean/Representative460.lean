import Main449
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWRep460
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401 KWFmu370 KWSeam449 KWSeam435S

noncomputable def rep (k : ℕ) (u : ℕ → MState k) : MState k :=
  fun m => limUnder atTop (fun n => u n m)

theorem lift_rep (k : ℕ) (u : ℕ → MState k) {p : Point} (hp : p ∈ Slab) :
    lift k (rep k u) p = limUnder atTop (fun n => lift k (u n) p) := by
  have hy : p 3 ∈ Icc (0 : ℝ) 4 := ⟨hp.1.le, hp.2.le⟩
  simp only [lift, dif_pos hy, rep]

theorem offgrid_tendsto (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e)
    {p : Point} (hp : p ∈ Slab) (hoff : p ∉ SeamGrid k) :
    Tendsto (fun n => lift k (u n) p) atTop (𝓝 (lift k (rep k u) p)) := by
  obtain ⟨F, hF, _, _⟩ := chart_limit_full _ (classSeq_cauchy k mu u hu hc)
  obtain ⟨z, q, hq, rfl⟩ := translate_cover k p hp hoff
  have ht := (hF.tendsto_at hq).const_smul (weight mu q)
  have he : (fun n => lift k (u n) (shift k z q)) =
      fun n => weight mu q • PhiF k mu (classSeq k mu u hu n) q := by
    funext n
    rw [lift_shift]
    exact lift_weight_PhiF k mu ⟨u n, hu n⟩ hq
  rw [← he] at ht
  rw [lift_rep k u hp, ht.limUnder_eq]
  exact ht

noncomputable def SeamValues (k : ℕ) (u : ℕ → MState k) : Prop :=
  ∀ p ∈ Slab ∩ SeamGrid k,
    Tendsto (fun n => lift k (u n) p) atTop (𝓝 (lift k (rep k u) p))

theorem hval_of_seam (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu)
    (hc : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      hmuNorm k (1/3) mu (u m - u n) < e)
    (hs : SeamValues k u) :
    ∀ p ∈ Slab, Tendsto (fun n => lift k (u n) p) atTop (𝓝 (lift k (rep k u) p)) := by
  intro p hp
  by_cases hg : p ∈ SeamGrid k
  · exact hs p ⟨hp, hg⟩
  · exact offgrid_tendsto k mu u hu hc hp hg
end KWRep460
