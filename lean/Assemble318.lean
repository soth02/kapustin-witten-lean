import CellLim318
/-! Job 318: assembly of the 305 D5 route. `contAt_of_pieces`: if a neighbourhood of `x₀` is covered by the closures
of finitely many open convex pieces on each of which `fderiv F` is uniformly continuous, then `fderiv F` is
continuous at `x₀` (seam points and corners included: each piece's one-sided limit is identified with `fderiv F`
by `cell_tendsto_fderiv`). `PieceCover` names the remaining cell-geometry/modulus obligation for `FwS`;
`HmuS_sub_HmuS2_of_pieces` closes card (i) conditionally on it, through 305's `G2_of_cont`. -/
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KWG2318
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHoelder283S KWG1305S

theorem contWithin_closure_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : (Fin 4 → ℝ) → E} {U O : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ}
    (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U) (hO : IsOpen O) (hcv : Convex ℝ O) (hsub : closure O ⊆ U)
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ y ∈ O, ∀ z ∈ O, dist y z < δ → ‖fderiv ℝ F y - fderiv ℝ F z‖ < ε) :
    ContinuousWithinAt (fun y => fderiv ℝ F y) (closure O) x₀ := by
  by_cases hx : x₀ ∈ closure O
  swap
  · have : 𝓝[closure O] x₀ = ⊥ := by
      rw [← not_mem_closure_iff_nhdsWithin_eq_bot, closure_closure]; exact hx
    unfold ContinuousWithinAt; rw [this]; exact tendsto_bot
  have lim : ∀ y ∈ closure O, Tendsto (fun z => fderiv ℝ F z) (𝓝[O] y) (𝓝 (fderiv ℝ F y)) := by
    intro y hy
    refine cell_tendsto_fderiv hO hcv hy (hFd.mono (subset_closure.trans hsub))
      (fun y' hy' => (hFd.continuousOn.continuousAt (hU.mem_nhds (hsub hy'))).continuousWithinAt)
      (hFd.differentiableAt (hU.mem_nhds (hsub hy))) (fun ε hε => ?_)
    obtain ⟨δ, hδ, h⟩ := hu ε hε
    refine ⟨δ / 2, by positivity, fun a ha b hb hya hyb => h a ha b hb ?_⟩
    calc dist a b ≤ dist a y + dist b y := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add hya hyb
      _ = δ := by ring
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hu (ε / 2) (by positivity)
  refine ⟨δ / 3, by positivity, fun {y} hy hyx => ?_⟩
  haveI : (𝓝[O] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
  haveI : (𝓝[O] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have T : Tendsto (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => dist (fderiv ℝ F p.1) (fderiv ℝ F p.2))
      (𝓝[O] y ×ˢ 𝓝[O] x₀) (𝓝 (dist (fderiv ℝ F y) (fderiv ℝ F x₀))) :=
    ((lim y hy).comp tendsto_fst).dist ((lim x₀ hx).comp tendsto_snd)
  have h1 : ∀ᶠ z in 𝓝[O] y, z ∈ O ∧ z ∈ ball y (δ / 3) :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y (by positivity)))
  have h2 : ∀ᶠ z in 𝓝[O] x₀, z ∈ O ∧ z ∈ ball x₀ (δ / 3) :=
    eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ (by positivity)))
  have ev : ∀ᶠ p in 𝓝[O] y ×ˢ 𝓝[O] x₀, dist (fderiv ℝ F p.1) (fderiv ℝ F p.2) ≤ ε / 2 := by
    filter_upwards [h1.prod_mk h2] with p hp
    rw [dist_eq_norm]
    refine (h p.1 hp.1.1 p.2 hp.2.1 ?_).le
    have t1 := dist_triangle p.1 y p.2
    have t2 := dist_triangle y x₀ p.2
    have b1 := mem_ball.1 hp.1.2
    have b2 := mem_ball.1 hp.2.2
    rw [dist_comm x₀ p.2] at t2
    linarith
  have := le_of_tendsto T ev
  linarith

theorem contAt_of_pieces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : (Fin 4 → ℝ) → E} {U : Set (Fin 4 → ℝ)} {x₀ : Fin 4 → ℝ} {n : ℕ} (O : Fin n → Set (Fin 4 → ℝ))
    (hU : IsOpen U) (hFd : DifferentiableOn ℝ F U)
    (hO : ∀ j, IsOpen (O j)) (hcv : ∀ j, Convex ℝ (O j)) (hsub : ∀ j, closure (O j) ⊆ U)
    (hcov : (⋃ j, closure (O j)) ∈ 𝓝 x₀)
    (hu : ∀ j, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ O j, ∀ z ∈ O j, dist y z < δ →
      ‖fderiv ℝ F y - fderiv ℝ F z‖ < ε) :
    ContinuousAt (fun y => fderiv ℝ F y) x₀ := by
  have hw : ContinuousWithinAt (fun y => fderiv ℝ F y) (⋃ j, closure (O j)) x₀ := by
    unfold ContinuousWithinAt
    rw [nhdsWithin_iUnion]
    exact tendsto_iSup.2 fun j => contWithin_closure_piece hU hFd (hO j) (hcv j) (hsub j) (hu j)
  exact hw.continuousAt hcov

theorem FwS_diffOn (k : ℕ) (mu : ℝ) (v : MState k) (hd : DifferentiableOn ℝ (lift k v) Slab) :
    DifferentiableOn ℝ (FwS k mu v) Slab := by
  unfold FwS
  refine DifferentiableOn.smul ?_ hd
  refine DifferentiableOn.rpow_const ?_ ?_
  · exact (((rS_contDiff (n := 1)).differentiable le_rfl).comp (differentiable_apply 3)).differentiableOn
  · intro x hx; exact Or.inl (rS_pos hx.1 hx.2).ne'

/-- The remaining obligation, named: near every slab point, finitely many open convex pieces whose closures stay in
the slab and cover a neighbourhood, with `fderiv (FwS k mu v)` uniformly continuous on each piece. -/
def PieceCover (k : ℕ) (mu : ℝ) (v : MState k) : Prop :=
  ∀ x₀ ∈ Slab, ∃ n : ℕ, ∃ O : Fin n → Set Point, (∀ j, IsOpen (O j)) ∧ (∀ j, Convex ℝ (O j)) ∧
    (∀ j, closure (O j) ⊆ Slab) ∧ (⋃ j, closure (O j)) ∈ 𝓝 x₀ ∧
    ∀ j, ∀ ε > 0, ∃ δ > 0, ∀ y ∈ O j, ∀ z ∈ O j, dist y z < δ →
      ‖fderiv ℝ (FwS k mu v) y - fderiv ℝ (FwS k mu v) z‖ < ε

theorem cont_of_pieces {k : ℕ} {mu : ℝ} {v : MState k} (hv : v ∈ HmuS k mu) (hP : PieceCover k mu v)
    (i : Fin 4) : ContinuousOn (fun p => rS (p 3) • fderiv ℝ (FwS k mu v) p (Pi.single i 1)) Slab := by
  intro x hx
  obtain ⟨n, O, hO, hcv, hsub, hcov, hu⟩ := hP x hx
  have hc := contAt_of_pieces O Slab_open (FwS_diffOn k mu v hv.1) hO hcv hsub hcov hu
  refine ContinuousAt.continuousWithinAt ?_
  have hc' : ContinuousAt (fun p => fderiv ℝ (FwS k mu v) p (Pi.single i 1)) x :=
    (ContinuousLinearMap.apply ℝ _ (Pi.single i 1 : Point)).continuous.continuousAt.comp (f := fun y => fderiv ℝ (FwS k mu v) y) hc
  exact ((rS_cont.comp (continuous_apply 3)).continuousAt).smul hc'

theorem G2_of_pieces {k : ℕ} {mu : ℝ} (h : ∀ v ∈ HmuS k mu, PieceCover k mu v) : G2Prop k mu :=
  G2_of_cont fun v hv i => cont_of_pieces hv (h v hv) i

/-- Card (i), conditional on the named `PieceCover` obligation. -/
theorem HmuS_sub_HmuS2_of_pieces {k : ℕ} {mu : ℝ} (h : ∀ v ∈ HmuS k mu, PieceCover k mu v) :
    HmuS k mu ⊆ HmuS2 k mu :=
  HmuS_sub_HmuS2_of_G2 (G2_of_pieces h)

end KWG2318
