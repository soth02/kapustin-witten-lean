import Input3CoordinateSegments

set_option autoImplicit false
open Set Filter Asymptotics Input3CoordinateSegments
open scoped Topology BigOperators
namespace Input3CoordinateFrechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map determined by four coordinate slopes. -/
noncomputable def total (d : Fin 4 → E) : Point →L[ℝ] E :=
  ∑ j : Fin 4, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).smulRight (d j)

theorem total_single (d : Fin 4 → E) (j : Fin 4) (a : ℝ) :
    total d (Pi.single j a) = a • d j := by
  simp [total,ContinuousLinearMap.sum_apply,Pi.single_apply,ite_smul]

private theorem zero_of_partials {U : Set Point} (hU : IsOpen U)
    {F : Point → E} {D : Fin 4 → Point → E} {x : Point} (hx : x ∈ U)
    (hc : ∀ j, ContinuousOn (D j) U) (hz : ∀ j, D j x = 0)
    (hd : ∀ p ∈ U, ∀ j, HasDerivAt (fun t : ℝ => F (p + Pi.single j t)) (D j p) 0) :
    HasFDerivAt F (0 : Point →L[ℝ] E) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  have hsmall (j : Fin 4) : ∀ᶠ p in 𝓝 x, ‖D j p‖ ≤ ε / 4 := by
    have hn := ((hc j).continuousAt (hU.mem_nhds hx)).norm.tendsto
    rw [hz j,norm_zero] at hn
    exact (hn.eventually_lt_const (by linarith : 0 < ε / 4)).mono (fun _ hh => hh.le)
  have hgood : {p | p ∈ U ∧ ∀ j, ‖D j p‖ ≤ ε / 4} ∈ 𝓝 x :=
    Filter.Eventually.and (hU.mem_nhds hx) (eventually_all.mpr hsmall)
  obtain ⟨δ, hδ, hgood'⟩ := Metric.mem_nhds_iff.mp hgood
  have hh : ∀ᶠ h : Point in 𝓝 0, ‖h‖ < δ := by
    simpa only [Metric.ball,dist_zero_right] using Metric.ball_mem_nhds (0 : Point) hδ
  filter_upwards [hh] with h hh
  have hpath (j : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      edge x h j t ∈ U ∧ ∀ i, ‖D i (edge x h j t)‖ ≤ ε / 4 :=
    hgood' ((edge_dist x h j ht).trans_lt hh)
  have hstep (j : Fin 4) : ‖F (node x h (j.val+1)) - F (node x h j)‖ ≤ ε / 4 * ‖h‖ :=
    edge_bound x h j (fun t ht => hd _ (hpath j t ht).1 j)
      (fun t ht => (hpath j t ht).2 j)
  have hnode (k : ℕ) (hk : k ≤ 4) : ‖F (node x h k) - F x‖ ≤ k * (ε / 4 * ‖h‖) := by
    induction k with
    | zero => simp [node_zero]
    | succ k ih =>
      have hj := hstep ⟨k,by omega⟩
      have hi := ih (by omega)
      have htri := dist_triangle (F (node x h (k+1))) (F (node x h k)) (F x)
      simp only [dist_eq_norm] at htri
      change ‖F (node x h (k+1)) - F (node x h k)‖ ≤ ε / 4 * ‖h‖ at hj
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith
  have hfour := hnode 4 le_rfl
  simp only [node_four, Nat.cast_ofNat] at hfour
  simpa only [ContinuousLinearMap.zero_apply, sub_zero] using
    (hfour.trans_eq (by ring : (4:ℝ) * (ε / 4 * ‖h‖) = ε * ‖h‖))

/-- Continuous coordinate derivatives on an open subset of the original
four-dimensional point space give its full Fréchet derivative. -/
theorem hasFDerivAt {U : Set Point} (hU : IsOpen U)
    {F : Point → E} {D : Fin 4 → Point → E} {x : Point} (hx : x ∈ U)
    (hc : ∀ j, ContinuousOn (D j) U)
    (hd : ∀ p ∈ U, ∀ j, HasDerivAt (fun t : ℝ => F (p + Pi.single j t)) (D j p) 0) :
    HasFDerivAt F (total (fun j => D j x)) x := by
  let L := total (fun j => D j x)
  let G (p : Point) := F p - L p
  let R (j : Fin 4) (p : Point) := D j p - D j x
  have hr (p : Point) (hp : p ∈ U) (j : Fin 4) :
      HasDerivAt (fun t : ℝ => G (p + Pi.single j t)) (R j p) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => L (p + Pi.single j t)) (D j x) 0 := by
      simpa only [map_add, L, total_single, one_smul] using
        (((hasDerivAt_id (0:ℝ)).smul_const (D j x)).const_add (L p))
    exact (hd p hp j).sub hlin
  have hh : HasFDerivAt G (0 : Point →L[ℝ] E) x := zero_of_partials (D := R) hU hx
    (fun j => (hc j).sub continuousOn_const) (fun j => sub_self _) hr
  have hf := hh.add (L.hasFDerivAt (x := x))
  simpa only [G, Pi.add_def, sub_add_cancel, zero_add] using hf

theorem fderiv_single {U : Set Point} (hU : IsOpen U)
    {F : Point → E} {D : Fin 4 → Point → E} {x : Point} (hx : x ∈ U)
    (hc : ∀ j, ContinuousOn (D j) U)
    (hd : ∀ p ∈ U, ∀ j, HasDerivAt (fun t : ℝ => F (p + Pi.single j t)) (D j p) 0)
    (j : Fin 4) : fderiv ℝ F x (Pi.single j 1) = D j x := by
  rw [(hasFDerivAt hU hx hc hd).fderiv, total_single, one_smul]

end Input3CoordinateFrechet
