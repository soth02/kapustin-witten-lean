import KWPoissonUniformLimit

noncomputable section
open Set Filter MeasureTheory KWCoordinateLaplacian KWBoxLinear KWRLap453 KWScalarBox
open scoped ContDiff Topology
namespace KWPoisson

/-- Distributional Δu=g, with the actual Cartesian Laplacian, volume and interior tests. -/
def WeakOn (O : Set Point) (u g : Point → ℝ) : Prop :=
  ∀ φ : Point → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ O →
    (∫ p, u p*classicalLap φ p-g p*φ p) = 0

private theorem force_limit {n : ℕ} (hn : 0 < n) (f : Field n) {p : Point} (hp : p ∈ interior (domain n)) :
    Tendsto (fun k => lift (trial hn f k).force p) atTop (𝓝 (lift f p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := local_forcing hn f (isCompact_singleton (x := p)) (singleton_subset_iff.mpr hp) (half_pos hε)
  exact h.mono fun k hk => (show dist _ _ ≤ ε/2 from hk p (mem_singleton _)).trans_lt (half_lt_self hε)

theorem inverse_weak {n : ℕ} (hn : 0 < n) (f : Field n) :
    WeakOn (interior (domain n)) (lift (inverse hn f)) (fun p => -lift f p) := by
  intro φ hφ hc hs
  let S := tsupport φ
  have hm : MeasurableSet S := (isClosed_tsupport _).measurableSet
  have hK : S ⊆ domain n := hs.trans interior_subset
  let a := trial hn f
  let W (k : ℕ) (p : Point) := (a k).val p*classicalLap φ p + lift (a k).force p*φ p
  let L (p : Point) := lift (inverse hn f) p*classicalLap φ p + lift f p*φ p
  let B (p : Point) := (‖f‖+1)*cap n 0 p*|classicalLap φ p|+(‖f‖+1)*|φ p|
  have hB : Continuous B :=
    ((continuous_const.mul (cap_smooth n 0).continuous).mul (lap_cont hφ).abs).add (continuous_const.mul hφ.continuous.abs)
  have hlim : Tendsto (fun k => ∫ p in S, W k p) atTop (𝓝 (∫ p in S, L p)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall fun k => ((((a k).solves.1.continuous.continuousOn.mul (lap_cont hφ).continuousOn).add
        (((lift_cont _).mono hK).mul hφ.continuous.continuousOn))).aestronglyMeasurable hm
    · apply Eventually.of_forall
      intro k
      apply (ae_restrict_mem hm).mono
      intro p hp
      let x : domain n := ⟨p,hK hp⟩
      have hx := axial_bound hn (a k) 0 x
      have hg := force_bound hn (a k) x
      dsimp only [W,B]
      rw [Real.norm_eq_abs,lift_mem _ x.property]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (mul_le_mul_of_nonneg_right hg (abs_nonneg _)))
    · exact hB.continuousOn.integrableOn_compact hc
    · apply (ae_restrict_mem hm).mono
      intro p hp
      let x : domain n := ⟨p,hK hp⟩
      have hu := (continuous_eval_const x).continuousAt.tendsto.comp (inverse_limit hn f)
      have hf := force_limit hn f (hs hp)
      dsimp only [W,L]
      rw [lift_mem _ x.property]
      exact (hu.mul tendsto_const_nhds).add (hf.mul tendsto_const_nhds)
  have zero (k : ℕ) : (∫ p in S, W k p) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [W,lap_zero_off (show x ∉ tsupport φ from hx),image_eq_zero_of_nmem_tsupport hx])]
    rw [← green_zero (K := domain n) (((a k).solves.1.of_le two_le_infty).contDiffOn) hφ hc hs]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ S
    · have e := (a k).solves.2.2 ⟨x,hK hx⟩
      simp only [W,lift_mem _ (hK hx)]
      linear_combination -φ x * e
    · simp [W,lap_zero_off (show x ∉ tsupport φ from hx),image_eq_zero_of_nmem_tsupport hx]
  have hz := tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0:ℝ))).congr fun k => (zero k).symm)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [L,lap_zero_off (show x ∉ tsupport φ from hx),image_eq_zero_of_nmem_tsupport hx])] at hz
  simpa only [neg_mul,sub_neg_eq_add,L] using hz

structure WeakBox (n : ℕ) where
  solve : Field n → Field n
  stable : Continuous solve
  zero_boundary : ∀ f p, p ∈ domain n \ interior (domain n) → lift (solve f) p = 0
  equation : ∀ f, WeakOn (interior (domain n)) (lift (solve f)) (fun p => -lift f p)

theorem flat_interior : interior (domain 0) = ∅ := by
  apply subset_empty_iff.mp
  intro p hp
  exfalso
  have h := rect_int.mp hp 2
  norm_num [coord,low,radius] at h
  change 1 < p.2.2 ∧ p.2.2 < 1 at h
  exact (lt_asymm h.1 h.2)

/-- Without any PDE assumptions, every continuous source on every closed box has a
continuous zero-boundary distributional solution, depending continuously on the source. -/
theorem weak_dirichlet (n : ℕ) : Nonempty (WeakBox n) := by
  by_cases hn : 0 < n
  · exact ⟨⟨inverse hn,inverse_cont hn,inverse_boundary hn,inverse_weak hn⟩⟩
  · have h0 : n = 0 := by omega
    subst n
    refine ⟨⟨fun _ => 0,continuous_const,fun _ _ hp => ?_,?_⟩⟩
    · rw [lift_mem _ hp.1]; rfl
    · intro f φ hφ hc hs
      have empty : tsupport φ = ∅ := subset_empty_iff.mp (flat_interior ▸ hs)
      have ef : φ = 0 := by
        funext x
        exact image_eq_zero_of_nmem_tsupport (by simp [empty])
      rw [ef]
      simp [classicalLap]

end KWPoisson
