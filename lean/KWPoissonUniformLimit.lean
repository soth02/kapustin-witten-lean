import KWPoissonTrial

noncomputable section
open Set Filter KWCoordinateLaplacian KWBoxLinear KWRLap453 KWScalarBox
open scoped Topology
namespace KWPoisson

private theorem boundary_gap {n k l : ℕ} (hn : 0 < n) (f : Field n)
    (a : Trial n k f) (b : Trial n l f) (i : Fin 3) (x : domain n) :
    |a.val x-b.val x| ≤ 2*(‖f‖+1)*cap n i x := by
  have h1 := axial_bound hn a i x
  have h2 := axial_bound hn b i x
  exact (abs_sub _ _).trans (by linarith)

theorem solution_cauchy {n : ℕ} (hn : 0 < n) (f : Field n) :
    CauchySeq (fun k => value (trial hn f k)) := by
  obtain ⟨B,hB,hbound⟩ := cap_bound n
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let M := ‖f‖+1
  have hm : 0 < M := by dsimp [M]; positivity
  let δ := ε/(8*M)
  let η := ε/(8*B)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hη : 0 < η := div_pos hε (by positivity)
  have ed : δ*(8*M)=ε := div_mul_cancel₀ _ (by positivity)
  have ee : η*(8*B)=ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (local_forcing hn f (core_compact n δ) (core_inside hδ) hη)
  refine ⟨N,fun k hk l hl => ?_⟩
  let a := trial hn f k
  let b := trial hn f l
  have hdiff {p : Point} (hp : p ∈ domain n) (i : Fin 3) (hi : cap n i p ≤ δ) :
      |a.val p-b.val p| ≤ 2*M*δ := (boundary_gap hn f a b i ⟨p,hp⟩).trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have hcore := compare_abs (core_compact n δ) (inter_subset_left : core n δ ⊆ domain n)
    (a.solves.1.of_le two_le_infty) (b.solves.1.of_le two_le_infty) 0 (c := 2*M*δ) (e := 2*η) (by positivity)
    (fun p hp => by obtain ⟨i,hi⟩ := core_edge hδ hp; exact hdiff hp.1.1 i hi)
    (by
      intro p hp
      have hc := interior_subset hp
      let x : domain n := ⟨p,hc.1⟩
      have ea := hN k hk p hc
      have eb := hN l hl p hc
      rw [lift_mem _ hc.1,lift_mem f hc.1] at ea eb
      rw [a.solves.2.2 x,show classicalLap b.val p = -b.force x by linarith [b.solves.2.2 x]]
      change |a.force x-f x| ≤ η at ea
      change |b.force x-f x| ≤ η at eb
      have ha := abs_le.mp ea
      have hb := abs_le.mp eb
      exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩)
  have ub : dist (value a) (value b) ≤ 2*M*δ+2*η*B := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro x
    change |a.val x-b.val x| ≤ _
    by_cases hx : x.val ∈ core n δ
    · exact (hcore x hx).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hbound x x.property) (by positivity)) _)
    · have nall : ¬ ∀ i, δ ≤ cap n i x := fun h => hx ⟨x.property,h⟩
      push_neg at nall
      obtain ⟨i,hi⟩ := nall
      exact (hdiff x.property i hi.le).trans (le_add_of_nonneg_right (by positivity))
  exact ub.trans_lt (by nlinarith)

noncomputable def inverse {n : ℕ} (hn : 0 < n) (f : Field n) : Field n :=
  (cauchySeq_tendsto_of_complete (solution_cauchy hn f)).choose

theorem inverse_limit {n : ℕ} (hn : 0 < n) (f : Field n) :
    Tendsto (fun k => value (trial hn f k)) atTop (𝓝 (inverse hn f)) :=
  (cauchySeq_tendsto_of_complete (solution_cauchy hn f)).choose_spec

theorem inverse_boundary {n : ℕ} (hn : 0 < n) (f : Field n) (p : Point)
    (hp : p ∈ domain n \ interior (domain n)) : lift (inverse hn f) p = 0 := by
  let x : domain n := ⟨p,hp.1⟩
  have he := (continuous_eval_const x).continuousAt.tendsto.comp (inverse_limit hn f)
  rw [lift_mem _ hp.1]
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr (fun k => ((trial hn f k).solves.2.1 p hp).symm))

theorem inverse_lipschitz {n : ℕ} (hn : 0 < n) : ∃ B : ℝ, 0 < B ∧ ∀ f g : Field n,
    dist (inverse hn f) (inverse hn g) ≤ B*dist f g := by
  obtain ⟨B,hB,capB⟩ := cap_bound n
  refine ⟨B,hB,fun f g => ?_⟩
  have finite (k : ℕ) : dist (value (trial hn f k)) (value (trial hn g k)) ≤ B*(dist f g+2*step k) := by
    let a := trial hn f k
    let b := trial hn g k
    have e : 0 ≤ dist f g+2*step k := add_nonneg dist_nonneg (mul_nonneg (by norm_num) (step_pos k).le)
    have hb := compare_abs (compact_box _) (Subset.rfl : domain n ⊆ domain n)
      (a.solves.1.of_le two_le_infty) (b.solves.1.of_le two_le_infty) 0 (c := 0) e
      (fun p hp => by simp [a.solves.2.1 p hp,b.solves.2.1 p hp]) (by
        intro p hp
        let x : domain n := ⟨p,interior_subset hp⟩
        rw [a.solves.2.2 x,show classicalLap b.val p = -b.force x by linarith [b.solves.2.2 x]]
        exact forces_close hn a b x)
    apply (ContinuousMap.dist_le (mul_nonneg hB.le e)).mpr
    intro x
    change |a.val x-b.val x| ≤ _
    rw [mul_comm B]
    have hx := hb x x.property
    rw [zero_add] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left (capB x x.property) e)
  have hz : Tendsto (fun k => B*(dist f g+2*step k)) atTop (𝓝 (B*dist f g)) := by
    simpa [step] using (tendsto_const_nhds (x := B)).mul
      ((tendsto_const_nhds (x := dist f g)).add ((tendsto_const_nhds (x := (2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat))
  exact le_of_tendsto_of_tendsto ((inverse_limit hn f).dist (inverse_limit hn g)) hz (Eventually.of_forall finite)

theorem inverse_cont {n : ℕ} (hn : 0 < n) : Continuous (@inverse n hn) := by
  obtain ⟨B,hB,he⟩ := inverse_lipschitz hn
  exact (LipschitzWith.of_dist_le_mul (K := ⟨B,hB.le⟩) he).continuous

end KWPoisson
