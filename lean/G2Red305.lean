import G1Seam305
/-! Job 305 (after G1): the G1 seam argument for a generic periodic field (`gen_strict`, `gen_closed`), and G2
reduced to one continuity statement (`G2_of_cont`). -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWG1305S
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHoelder283S

theorem gen_strict {E : Type*} [NormedAddCommGroup E] {k : ℕ} {G : Point → E} {C : ℝ} (hC : 0 ≤ C)
    (hc : ContinuousOn G Slab)
    (hper : ∀ p τ : Point, τ 3 = 0 → (∀ i : Fin 4, i ≠ 3 → ∃ n : ℤ, τ i = n * (2 * a k)) → G (p + τ) = G p)
    (hsup : ∀ p ∈ Q0box k, ‖G p‖ ≤ C)
    (hhol : ∀ p ∈ Q0box k, ∀ q ∈ Q0box k, dist p q ≤ rS (p 3) / 2 → ‖G p - G q‖ ≤ C * (dist p q / rS (p 3)) ^ (1/3 : ℝ)) :
    (∀ p ∈ Slab, ‖G p‖ ≤ C) ∧
      ∀ p ∈ Slab, ∀ q ∈ Slab, dist p q < rS (p 3) / 2 →
        ‖G p - G q‖ ≤ 2 * C * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
  have hγ : (0:ℝ) < 1/3 := by norm_num
  have ha3 := a_ge k
  -- cell-local bounds on sub-boxes
  have cell : ∀ α β : ℝ, 0 < α → α < β → β < 4 → ∀ x ∈ Box k α β, ∀ y ∈ Box k α β,
      dist x y < rS (x 3) / 2 → ‖G x - G y‖ ≤ C * (dist x y / rS (x 3)) ^ (1/3 : ℝ) := by
    intro α β h0 hab h4 x hx y hy hxy
    have hx' := Box_sub h0.le h4.le hx
    have hy' := Box_sub h0.le h4.le hy
    exact hhol x hx' y hy' hxy.le
  refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · obtain ⟨τ, h3, hτ, hred⟩ := reduce k p
    set α := p 3 / 2; set β := (p 3 + 4) / 2
    have h0 : 0 < α := by simp only [α]; linarith [hp.1]
    have hab : α < β := by simp only [α, β]; linarith [hp.1, hp.2]
    have h4 : β < 4 := by simp only [β]; linarith [hp.2]
    have hmem : p + τ ∈ closure (Box k α β) := by
      rw [mem_closure_Box hab]; intro i
      by_cases hi : i = 3
      · subst hi; simp only [if_pos rfl, Pi.add_apply, h3, add_zero, α, β]
        constructor <;> linarith [hp.1, hp.2]
      · rw [if_neg hi]; exact ⟨(hred i hi).1, (hred i hi).2.le⟩
    have key := KWHoelder283.closure_le_pairs (U := Box k α β) (W := univ) isOpen_univ
      (Φ := fun z => ‖G z.1‖) (Ψ := fun _ => C)
      (((hc.mono fun x hx => closure_Box_slab hab h0 h4 hx).comp continuousOn_fst
        (fun z hz => hz.1)).norm) continuousOn_const
      (fun z hz => by
        have hz' := Box_sub h0.le h4.le hz.1.1
        simp only; exact hsup z.1 hz')
      (p + τ, p + τ) ⟨⟨hmem, hmem⟩, mem_univ _⟩
    simp only at key
    rw [hper p τ h3 hτ] at key
    linarith
  · obtain ⟨τ, h3, hτ, hred⟩ := reduce k p
    set p' := p + τ with hp'
    set q' := q + τ with hq'
    have ep : G p' = G p := hper p τ h3 hτ
    have eq : G q' = G q := hper q τ h3 hτ
    have p3 : p' 3 = p 3 := by simp [p', h3]
    have q3 : q' 3 = q 3 := by simp [q', h3]
    have dd : dist p' q' = dist p q := dist_add_right p q τ
    set d := dist p q
    set r := rS (p 3)
    have hr : 0 < r := rS_pos hp.1 hp.2
    have hr4 : r ≤ 4 := rS_le4 hp.1.le hp.2.le
    have hd2 : d < 2 := by linarith
    have cd : ∀ i, |p' i - q' i| ≤ d := fun i => by
      have := dist_le_pi_dist p' q' i; rw [Real.dist_eq, dd] at this; exact this
    set α := min (p 3) (q 3) / 2
    set β := (max (p 3) (q 3) + 4) / 2
    have h0 : 0 < α := by simp only [α]; have := lt_min hp.1 hq.1; linarith
    have hab : α < β := by
      simp only [α, β]; have := min_le_max (a := p 3) (b := q 3); have := lt_min hp.1 hq.1; linarith
    have h4 : β < 4 := by simp only [β]; have := max_lt hp.2 hq.2; linarith
    have hpα : α ≤ p 3 ∧ p 3 ≤ β := by
      simp only [α, β]; constructor <;> linarith [min_le_left (p 3) (q 3), le_max_left (p 3) (q 3),
        hp.1, hp.2, hq.1, hq.2, lt_min hp.1 hq.1, max_lt hp.2 hq.2]
    have hqα : α ≤ q 3 ∧ q 3 ≤ β := by
      simp only [α, β]; constructor <;> linarith [min_le_right (p 3) (q 3), le_max_right (p 3) (q 3),
        hp.1, hp.2, hq.1, hq.2, lt_min hp.1 hq.1, max_lt hp.2 hq.2]
    set σ : Point := fun i => if i = 3 then 0 else if a k < q' i then 2 * a k else if q' i < -a k then -(2 * a k) else 0
    set m : Point := fun i => if i = 3 then p' 3 else if a k < q' i then a k else if q' i < -a k then -a k else p' i
    have hσ3 : (-σ) 3 = 0 := by simp [σ]
    have hσ : ∀ i : Fin 4, i ≠ 3 → ∃ n : ℤ, (-σ) i = n * (2 * a k) := by
      intro i hi
      simp only [σ, Pi.neg_apply, if_neg hi]
      split_ifs
      · exact ⟨-1, by push_cast; ring⟩
      · exact ⟨1, by push_cast; ring⟩
      · exact ⟨0, by simp⟩
    have tm : G (m - σ) = G m := by
      rw [sub_eq_add_neg]; exact hper m (-σ) hσ3 hσ
    have tq : G (q' - σ) = G q' := by
      rw [sub_eq_add_neg]; exact hper q' (-σ) hσ3 hσ
    have m3 : m 3 = p 3 := by simp [m, p3]
    have ms3 : (m - σ) 3 = p 3 := by simp [m, σ, p3]
    have mp' : p' ∈ closure (Box k α β) := by
      rw [mem_closure_Box hab]; intro i
      by_cases hi : i = 3
      · subst hi; rw [if_pos rfl, p3]; exact hpα
      · rw [if_neg hi]; exact ⟨(hred i hi).1, (hred i hi).2.le⟩
    have mm : m ∈ closure (Box k α β) := by
      rw [mem_closure_Box hab]; intro i
      by_cases hi : i = 3
      · subst hi; rw [if_pos rfl, m3]; exact hpα
      · rw [if_neg hi]; have := hred i hi; simp only [m, if_neg hi]
        split_ifs <;> constructor <;> linarith [this.1, this.2]
    have mms : m - σ ∈ closure (Box k α β) := by
      rw [mem_closure_Box hab]; intro i
      by_cases hi : i = 3
      · subst hi; rw [if_pos rfl, ms3]; exact hpα
      · rw [if_neg hi]; have := hred i hi; simp only [m, σ, Pi.sub_apply, if_neg hi]
        split_ifs <;> constructor <;> linarith [this.1, this.2]
    have mqs : q' - σ ∈ closure (Box k α β) := by
      rw [mem_closure_Box hab]; intro i
      by_cases hi : i = 3
      · subst hi; simp only [if_pos rfl, Pi.sub_apply, σ, sub_zero, q3]; simpa using hqα
      · rw [if_neg hi]; have := hred i hi; have c := abs_le.1 (cd i)
        simp only [σ, Pi.sub_apply, if_neg hi]
        split_ifs <;> constructor <;> linarith [this.1, this.2, c.1, c.2]
    have d1 : dist p' m ≤ d := by
      refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      rw [Real.dist_eq]
      by_cases hi : i = 3
      · subst hi; simp only [m, if_pos rfl, sub_self, abs_zero]; exact dist_nonneg
      · have := hred i hi; have c := abs_le.1 (cd i)
        simp only [m, if_neg hi]
        rw [abs_le]
        split_ifs <;> constructor <;> linarith [this.1, this.2, c.1, c.2]
    have d2 : dist m q' ≤ d := by
      refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      rw [Real.dist_eq]
      by_cases hi : i = 3
      · subst hi; simp only [m, if_pos rfl]; exact cd 3
      · have := hred i hi; have c := abs_le.1 (cd i)
        simp only [m, if_neg hi]
        rw [abs_le]
        split_ifs <;> constructor <;> linarith [this.1, this.2, c.1, c.2]
    have ds : dist (m - σ) (q' - σ) = dist m q' := dist_sub_right m q' σ
    have leg1 := box_ext hab h0 h4 hγ (hc) (cell α β h0 hab h4) p' mp' m mm
      (by rw [p3]; exact lt_of_le_of_lt d1 hpq)
    have leg2 := box_ext hab h0 h4 hγ (hc) (cell α β h0 hab h4) (m - σ) mms (q' - σ) mqs
      (by rw [ms3, ds]; exact lt_of_le_of_lt d2 hpq)
    rw [p3] at leg1
    rw [ms3, ds, tm, tq] at leg2
    have K0 : 0 ≤ C * (d / r) ^ (1/3 : ℝ) := mul_nonneg hC (Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _)
    have l1 : ‖G p' - G m‖ ≤ C * (d / r) ^ (1/3 : ℝ) :=
      leg1.trans (mul_le_mul_of_nonneg_left (rpow_mono hγ hr dist_nonneg d1) hC)
    have l2 : ‖G m - G q'‖ ≤ C * (d / r) ^ (1/3 : ℝ) :=
      leg2.trans (mul_le_mul_of_nonneg_left (rpow_mono hγ hr dist_nonneg d2) hC)
    have := two_legs_K K0 l1 l2
    rw [ep, eq] at this
    calc ‖G p - G q‖ ≤ 2 * (C * (d / r) ^ (1/3 : ℝ)) := this
      _ = 2 * C * (d / r) ^ (1/3 : ℝ) := by ring



theorem gen_closed {E : Type*} [NormedAddCommGroup E] {k : ℕ} {G : Point → E} {C : ℝ} (hC : 0 ≤ C)
    (hc : ContinuousOn G Slab)
    (hper : ∀ p τ : Point, τ 3 = 0 → (∀ i : Fin 4, i ≠ 3 → ∃ n : ℤ, τ i = n * (2 * a k)) → G (p + τ) = G p)
    (hsup : ∀ p ∈ Q0box k, ‖G p‖ ≤ C)
    (hhol : ∀ p ∈ Q0box k, ∀ q ∈ Q0box k, dist p q ≤ rS (p 3) / 2 → ‖G p - G q‖ ≤ C * (dist p q / rS (p 3)) ^ (1/3 : ℝ)) :
    C0BoundS (1/3) (2 * C) G := by
  obtain ⟨hsup', hhol'⟩ := gen_strict hC hc hper hsup hhol
  refine ⟨fun p hp => (hsup' p hp).trans (by linarith), fun p hp q hq hpq => ?_⟩
  set r := rS (p 3)
  have hr : 0 < r := rS_pos hp.1 hp.2
  set d := dist p q
  set qt : ℝ → Point := fun t => p + t • (q - p) with hqt
  have qt3 : ∀ t, qt t 3 = p 3 + t * (q 3 - p 3) := fun t => by simp [qt]
  have dqt : ∀ t, 0 ≤ t → dist p (qt t) = t * d := fun t ht => by
    simp only [qt, dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    rw [← dist_eq_norm, dist_comm]
  have bound : ∀ t ∈ Ioo (0:ℝ) 1, ‖G p - G (qt t)‖ ≤ 2 * C * (d / r) ^ (1/3 : ℝ) := by
    intro t ht
    have hs : qt t ∈ Slab := by
      constructor <;> rw [qt3] <;> nlinarith [hp.1, hp.2, hq.1, hq.2, ht.1, ht.2]
    have hlt : dist p (qt t) < r / 2 := by
      rw [dqt t ht.1.le]
      have : t * d ≤ t * (r / 2) := mul_le_mul_of_nonneg_left hpq ht.1.le
      nlinarith [ht.2]
    refine (hhol' p hp (qt t) hs hlt).trans ?_
    refine mul_le_mul_of_nonneg_left (rpow_mono (by norm_num) hr dist_nonneg ?_) (by linarith)
    rw [dqt t ht.1.le]
    have : t * d ≤ 1 * d := mul_le_mul_of_nonneg_right ht.2.le dist_nonneg
    linarith
  have hT : Tendsto qt (𝓝[<] (1:ℝ)) (𝓝 q) := by
    have hq : Continuous qt := continuous_const.add (continuous_id.smul continuous_const)
    have h := hq.tendsto 1
    have e : qt 1 = q := by simp [qt]
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcq : ContinuousAt (G) q := hc.continuousAt (Slab_open.mem_nhds hq)
  have hL : Tendsto (fun t => ‖G p - G (qt t)‖) (𝓝[<] (1:ℝ))
      (𝓝 ‖G p - G q‖) :=
    ((hcq.tendsto.comp hT).const_sub _).norm
  refine le_of_tendsto hL ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with t ht1 ht0
  exact bound t ⟨ht0, ht1⟩


theorem fderiv_FwS_transl (k : ℕ) (mu : ℝ) (v : MState k) (p τ : Point) (h3 : τ 3 = 0)
    (hτ : ∀ i : Fin 4, i ≠ 3 → ∃ n : ℤ, τ i = n * (2 * a k)) :
    fderiv ℝ (FwS k mu v) (p + τ) = fderiv ℝ (FwS k mu v) p := by
  have e : (fun x => FwS k mu v (x + τ)) = FwS k mu v := funext fun x => FwS_transl k mu v x τ h3 hτ
  rw [← fderiv_comp_add_right, e]

theorem fderiv_FwS_box (k : ℕ) (mu : ℝ) (v : MState k) {p : Point} (hp : p ∈ Q0box k) :
    fderiv ℝ (FwS k mu v) p = fderiv ℝ (fun p => rS (p 3) ^ (-mu) • T268 k v p) p := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(KWMW268Seam.Q0box_open k).mem_nhds hp] with x hx
  exact FwS_eq_box k mu v hx

/-- G2 reduced to continuity: if every derivative field `rS • ∂ᵢ FwS` is continuous on the slab, `G2Prop` holds
with constant `2C` (same seam argument as G1, via `gen_closed`). -/
theorem G2_of_cont {k : ℕ} {mu : ℝ}
    (hcont : ∀ v ∈ HmuS k mu, ∀ i : Fin 4,
      ContinuousOn (fun p => rS (p 3) • fderiv ℝ (FwS k mu v) p (Pi.single i 1)) Slab) : G2Prop k mu := by
  intro v hv
  have hv' := hv
  obtain ⟨-, -, C, hC, -, hder⟩ := hv'
  refine ⟨2 * C, by linarith, fun i => gen_closed (k := k) hC (hcont v hv i) (fun p τ h3 hτ => ?_) (fun p hp => ?_)
    (fun p hp q hq hpq => ?_)⟩
  · simp only [fderiv_FwS_transl k mu v p τ h3 hτ, Pi.add_apply, h3, add_zero]
  · rw [fderiv_FwS_box k mu v hp]; exact (hder i).1 p hp
  · rw [fderiv_FwS_box k mu v hp, fderiv_FwS_box k mu v hq]; exact (hder i).2 p hp q hq hpq

end KWG1305S
