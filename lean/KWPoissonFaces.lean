import KWPoissonRectangle

noncomputable section
open Set KWCoordinateLaplacian KWRLap453 KWBoxLinear
open scoped ContDiff Topology
namespace KWPoisson

noncomputable def cap (n : ℕ) (i : Fin 3) (p : Point) :=
  (coord i p-low n i)*(radius n-coord i p)/2

theorem cap_smooth (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (cap n i) :=
  (((coord_smooth i).sub contDiff_const).mul (contDiff_const.sub (coord_smooth i))).div_const 2

theorem cap_nonneg {n : ℕ} (i : Fin 3) {p : Point} (hp : p ∈ domain n) : 0 ≤ cap n i p :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (rect.mp hp i).1) (sub_nonneg.mpr (rect.mp hp i).2)) (by norm_num)

theorem cap_lap (n : ℕ) (i : Fin 3) (p : Point) : classicalLap (cap n i) p = -1 := by
  have jet (a b z : ℝ) : deriv (deriv (fun t : ℝ => (t-a)*(b-t)/2)) z = -1 := by
    have e : deriv (fun t : ℝ => (t-a)*(b-t)/2) = fun t => (b+a-2*t)/2 := by
      funext t
      convert ((((hasDerivAt_id t).sub_const a).mul ((hasDerivAt_id t).const_sub b)).div_const 2).deriv using 1
      simp; ring
    rw [e]
    convert ((((hasDerivAt_id z).const_mul 2).const_sub (b+a)).div_const 2).deriv using 1
    norm_num
  rw [← reg_lap ((cap_smooth n i).of_le two_le_infty)]
  fin_cases i
  · change deriv (deriv (fun t : ℝ => (t-low n 0)*(radius n-t)/2)) p.1 + deriv (deriv (fun _ : ℝ => (p.1-low n 0)*(radius n-p.1)/2)) p.2.1 + deriv (deriv (fun _ : ℝ => (p.1-low n 0)*(radius n-p.1)/2)) p.2.2 = -1
    simp [jet]
  · change deriv (deriv (fun _ : ℝ => (p.2.1-low n 1)*(radius n-p.2.1)/2)) p.1 + deriv (deriv (fun t : ℝ => (t-low n 1)*(radius n-t)/2)) p.2.1 + deriv (deriv (fun _ : ℝ => (p.2.1-low n 1)*(radius n-p.2.1)/2)) p.2.2 = -1
    simp [jet]
  · change deriv (deriv (fun _ : ℝ => (p.2.2-low n 2)*(radius n-p.2.2)/2)) p.1 + deriv (deriv (fun _ : ℝ => (p.2.2-low n 2)*(radius n-p.2.2)/2)) p.2.1 + deriv (deriv (fun t : ℝ => (t-low n 2)*(radius n-t)/2)) p.2.2 = -1
    simp [jet]

/-- The three axial parabola barriers vanish on every face collectively. -/
theorem cap_face {n : ℕ} {p : Point} (hp : p ∈ domain n \ interior (domain n)) :
    ∃ i, cap n i p = 0 := by
  obtain ⟨i,h|h⟩ := face hp <;> exact ⟨i,by simp [cap,h]⟩

noncomputable def core (n : ℕ) (δ : ℝ) : Set Point := domain n ∩ {p | ∀ i, δ ≤ cap n i p}

theorem core_compact (n : ℕ) (δ : ℝ) : IsCompact (core n δ) := by
  apply (KWScalarBox.compact_box _).inter_right
  rw [show {p : Point | ∀ i, δ ≤ cap n i p} = ⋂ i, {p | δ ≤ cap n i p} by ext; simp]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (cap_smooth n i).continuous)

theorem core_inside {n : ℕ} {δ : ℝ} (hδ : 0 < δ) : core n δ ⊆ interior (domain n) := by
  intro p hp
  by_contra hn
  obtain ⟨i,hi⟩ := cap_face ⟨hp.1,hn⟩
  exact (hδ.trans_le (hp.2 i)).ne' hi

theorem core_edge {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {p : Point}
    (hp : p ∈ core n δ \ interior (core n δ)) : ∃ i, cap n i p ≤ δ := by
  by_contra! h
  have ho : IsOpen {x : Point | ∀ i, δ < cap n i x} := by
    rw [show {x : Point | ∀ i, δ < cap n i x} = ⋂ i, {x | δ < cap n i x} by ext; simp]
    exact isOpen_iInter_of_finite
      (fun i : Fin 3 => isOpen_lt continuous_const (cap_smooth n i).continuous)
  apply hp.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [isOpen_interior.mem_nhds (core_inside hδ hp.1),ho.mem_nhds h] with x hx hbi
  exact ⟨interior_subset hx, fun i => (hbi i).le⟩

theorem cap_bound (n : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ p ∈ domain n, cap n 0 p ≤ B := by
  obtain ⟨M,hM⟩ := ((KWScalarBox.compact_box _).bddAbove_image (cap_smooth n 0).continuous.continuousOn)
  exact ⟨|M|+1,by positivity,fun p hp => (hM ⟨p,hp,rfl⟩).trans (by linarith [le_abs_self M])⟩

private theorem compare_one {n : ℕ} {D : Set Point} (hc : IsCompact D) (hs : D ⊆ domain n)
    {u v : Point → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (i : Fin 3) {c e : ℝ} (he : 0 ≤ e)
    (hb : ∀ p ∈ D \ interior D, u p-v p ≤ c)
    (hd : ∀ p ∈ interior D, -classicalLap u p+classicalLap v p ≤ e) :
    ∀ p ∈ D, u p-v p ≤ c+e*cap n i p := by
  let b := fun p => e*cap n i p
  have hcap := (cap_smooth n i).of_le two_le_infty
  have h2 : ContDiff ℝ 2 b := contDiff_const.mul hcap
  have hl (p : Point) : classicalLap (fun x => (v x+c)+b x) p = classicalLap v p-e := by
    rw [lap_add (hv.add contDiff_const) h2,lap_add hv contDiff_const,lap_scale hcap,cap_lap]
    simp [classicalLap,sub_eq_add_neg]
  have h := maximum hc (fun _ => 0) u (fun x => (v x+c)+b x) hu.continuous.continuousOn
    (((hv.add contDiff_const).add h2).continuous.continuousOn) hu.contDiffOn ((hv.add contDiff_const).add h2).contDiffOn
    (fun p hp => by
      have h0 := mul_nonneg he (cap_nonneg i (hs hp.1))
      dsimp [b]
      linarith [hb p hp])
    (fun _ _ => le_rfl) (fun p hp => by simp only [zero_mul,zero_sub,hl]; linarith [hd p hp])
  intro p hp
  have hh := h p hp
  dsimp [b] at hh
  linarith

theorem compare_abs {n : ℕ} {D : Set Point} (hc : IsCompact D) (hs : D ⊆ domain n)
    {u v : Point → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (i : Fin 3) {c e : ℝ} (he : 0 ≤ e)
    (hb : ∀ p ∈ D \ interior D, |u p-v p| ≤ c)
    (hd : ∀ p ∈ interior D, |-classicalLap u p+classicalLap v p| ≤ e) :
    ∀ p ∈ D, |u p-v p| ≤ c+e*cap n i p := by
  have h1 := compare_one hc hs hu hv i he (fun p hp => (le_abs_self _).trans (hb p hp))
    (fun p hp => (le_abs_self _).trans (hd p hp))
  have h2 := compare_one hc hs hv hu i (c := c) he (fun p hp => by linarith [(abs_le.mp (hb p hp)).1])
    (fun p hp => by linarith [(abs_le.mp (hd p hp)).1])
  exact fun p hp => abs_le.mpr ⟨by linarith [h2 p hp],h1 p hp⟩

end KWPoisson
