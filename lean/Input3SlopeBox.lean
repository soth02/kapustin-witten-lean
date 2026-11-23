import Input3SlopeInterval

open Set Filter KWTargetPerturbation
open scoped Topology
set_option autoImplicit false
namespace Input3NearSlope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def box (low high : Point) : Set Point := {x | ∀ j, low j < x j ∧ x j < high j}

private theorem box_open (l u : Point) : IsOpen (box l u) := by
  rw [show box l u = ⋂ j, (fun x : Point => x j) ⁻¹' Ioo (l j) (u j) by ext x; simp [box]]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)

private theorem box_update {l u a : Point} (ha : a ∈ box l u) {j : Fin 4} {v : ℝ}
    (hv : v ∈ Ioo (l j) (u j)) : Function.update a j v ∈ box l u := by
  intro k
  by_cases h : k=j
  · subst k; simpa using hv
  · simpa [Function.update_of_ne h] using ha k

/-- Coordinate partials are only required at unequal heights, in an open rectangular chart. -/
theorem box_bound {F : Point → E} {l u : Point} {s L : ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn F (box l u))
    (hd : ∀ x ∈ box l u, x 3 ≠ s → ∀ j : Fin 4,
      DifferentiableAt ℝ (fun t : ℝ => F (Function.update x j t)) (x j) ∧
      ‖deriv (fun t : ℝ => F (Function.update x j t)) (x j)‖ ≤ L)
    {a b : Point} (ha : a ∈ box l u) (hb : b ∈ box l u) :
    dist (F b) (F a) ≤ 4*L*dist b a := by
  have edge {x : Point} (hx : x ∈ box l u) (j : Fin 4) {v : ℝ}
      (hv : v ∈ Ioo (l j) (u j)) (hj : j=3 ∨ x 3 ≠ s) :
      dist (F (Function.update x j v)) (F x) ≤ L*dist v (x j) := by
    let f := fun t : ℝ => F (Function.update x j t)
    have hline : Continuous (Function.update x j : ℝ → Point) := (continuous_const (y:=x)).update j (continuous_id (X:=ℝ))
    have hcont : ContinuousOn f (Ioo (l j) (u j)) :=
      hc.comp hline.continuousOn (fun _ ht => box_update hx ht)
    have hdiff (t : ℝ) (ht : t ∈ Ioo (l j) (u j)) (h : t ≠ s) :
        DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ L := by
      have hz : (Function.update x j t) 3 ≠ s := by
        by_cases he : j=3
        · subst j; simpa using h
        · simpa [Function.update_of_ne (Ne.symm he)] using hj.resolve_left he
      simpa [f, Function.update_idem] using hd _ (box_update hx ht) hz j
    have oriented (w z : ℝ) (hw : w ∈ Ioo (l j) (u j)) (hz : z ∈ Ioo (l j) (u j))
        (hwz : w ≤ z) : dist (f z) (f w) ≤ L*dist z w := by
      have sub : Icc w z ⊆ Ioo (l j) (u j) := fun t ht => ⟨hw.1.trans_le ht.1, ht.2.trans_lt hz.2⟩
      simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hwz)]
        using across_seam hwz (hcont.mono sub) (fun t ht => hdiff t (sub ⟨ht.1.le,ht.2.le⟩))
    have he : dist (f v) (f (x j)) ≤ L*dist v (x j) := by
      rcases le_total (x j) v with h | h
      · exact oriented _ _ (hx j) hv h
      · simpa only [dist_comm] using oriented _ _ hv (hx j) h
    simpa [f] using he
  have good {x : Point} (hx : x ∈ box l u) (hn : x 3 ≠ s) :
      dist (F b) (F x) ≤ 4*L*dist b x := by
    let x₁ := Function.update x 0 (b 0)
    let x₂ := Function.update x₁ 1 (b 1)
    let x₃ := Function.update x₂ 2 (b 2)
    have h₁ : x₁ ∈ box l u := box_update hx (hb 0)
    have h₂ : x₂ ∈ box l u := box_update h₁ (hb 1)
    have h₃ : x₃ ∈ box l u := box_update h₂ (hb 2)
    have last : Function.update x₃ 3 (b 3) = b := by
      ext j
      fin_cases j <;> simp (config := {decide := true}) [x₃,x₂,x₁,Function.update_apply]
    have e₀ := edge hx 0 (hb 0) (Or.inr hn)
    have e₁ := edge h₁ 1 (hb 1) (Or.inr (by simpa [x₁,Function.update_of_ne (by decide : (3:Fin 4) ≠ 0)] using hn))
    have e₂ := edge h₂ 2 (hb 2) (Or.inr (by simpa (config := {decide := true}) [x₂,x₁,Function.update_apply] using hn))
    have e₃ := edge h₃ 3 (hb 3) (Or.inl rfl)
    rw [last] at e₃
    have H (j : Fin 4) := mul_le_mul_of_nonneg_left (dist_le_pi_dist b x j) hL
    have k₁ : x₁ 1 = x 1 := by simp (config := {decide := true}) [x₁,Function.update_apply]
    have k₂ : x₂ 2 = x 2 := by simp (config := {decide := true}) [x₂,x₁,Function.update_apply]
    have k₃ : x₃ 3 = x 3 := by simp (config := {decide := true}) [x₃,x₂,x₁,Function.update_apply]
    rw [k₁] at e₁
    rw [k₂] at e₂
    rw [k₃] at e₃
    change dist (F x₁) (F x) ≤ _ at e₀
    change dist (F x₂) (F x₁) ≤ _ at e₁
    change dist (F x₃) (F x₂) ≤ _ at e₂
    linarith only [dist_triangle (F b) (F x₃) (F x),
      dist_triangle (F x₃) (F x₂) (F x), dist_triangle (F x₂) (F x₁) (F x),
      e₀,e₁,e₂,e₃,H 0,H 1,H 2,H 3]
  by_cases hn : a 3 ≠ s
  · exact good ha hn
  have he := not_ne_iff.mp hn
  let v := fun t : ℝ => Function.update a 3 t
  have hv : Continuous v := (continuous_const (y:=a)).update 3 (continuous_id (X:=ℝ))
  have heq : v s = a := by simp [v,← he]
  have ht : Tendsto v (𝓝[>] s) (𝓝 a) := heq ▸ hv.continuousAt.continuousWithinAt.tendsto
  have hfa := (hc.continuousAt ((box_open l u).mem_nhds ha)).tendsto.comp ht
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hfa)
    (tendsto_const_nhds.mul (tendsto_const_nhds.dist ht))
  filter_upwards [ht ((box_open l u).mem_nhds ha), self_mem_nhdsWithin] with t hbox hts
  exact good hbox (by simpa [v] using (ne_of_gt hts))

end Input3NearSlope
