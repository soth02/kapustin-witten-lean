import Seam283
import Review272
import G1First305
/-! Job 305: G1 on the real objects. For `v ∈ HmuS k mu` (272) the value clause of 283's `HmuS2`
(`C0BoundS` for `FwS k mu v`) holds with constant `2C`, where `C` is the cube-local `HmuG` constant.
Route (283 REVIEW D5): reduce `p` to the fundamental cell by an integer translation (`lift_transl`); every
tangential coordinate of `q` then crosses at most one seam; the seam point `m` (crossing coordinates at
seam values, height of `p`) lies in the closed cells of `p` and of `q`; both legs are cell-local
(accepted `closure_le_pairs`) and no longer than `dist p q`, so `two_leg` gives `2C`. The strict window is
done first; the closed case `dist = r/2` follows by a limit along the segment. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWG1305S
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHoelder283S

/-- Open sub-box of `Q0box k` with heights in `(α, β)`. -/
def Box (k : ℕ) (α β : ℝ) : Set Point :=
  Set.univ.pi (fun i : Fin 4 => if i = 3 then Ioo α β else Ioo (-a k) (a k))

theorem three_ne (j : Fin 3) : Fin.castSucc j ≠ (3 : Fin 4) := by
  intro h; have := congrArg Fin.val h; simp at this; omega

theorem Box_sub {k : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 4) : Box k α β ⊆ Q0box k := by
  intro x hx
  have h3 := hx 3 (mem_univ _); simp only [if_pos rfl] at h3
  refine ⟨fun j => ?_, by linarith [h3.1], by linarith [h3.2]⟩
  have := hx (Fin.castSucc j) (mem_univ _)
  simpa [three_ne j] using this

theorem mem_closure_Box {k : ℕ} {α β : ℝ} (hab : α < β) {x : Point} :
    x ∈ closure (Box k α β) ↔ ∀ i : Fin 4, x i ∈ (if i = 3 then Icc α β else Icc (-a k) (a k)) := by
  have ha : -a k < a k := by linarith [a_pos k]
  unfold Box; rw [closure_pi_set]
  simp only [Set.mem_pi, mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  split_ifs <;> simp [closure_Ioo hab.ne, closure_Ioo ha.ne]

theorem closure_Box_slab {k : ℕ} {α β : ℝ} (hab : α < β) (hα : 0 < α) (hβ : β < 4) {x : Point}
    (hx : x ∈ closure (Box k α β)) : x ∈ Slab := by
  have := (mem_closure_Box hab).1 hx 3; simp only [if_pos rfl] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Integer tangential translations preserve the periodic lift. -/
theorem lift_transl (k : ℕ) {V : Type*} [Zero V] (u : MPt k → V) (p τ : Point) (h3 : τ 3 = 0)
    (hτ : ∀ i : Fin 4, i ≠ 3 → ∃ n : ℤ, τ i = n * (2 * a k)) : lift k u (p + τ) = lift k u p := by
  have e3 : (p + τ) 3 = p 3 := by simp [h3]
  unfold lift
  by_cases h : p 3 ∈ Icc (0:ℝ) 4
  · rw [dif_pos (by rw [e3]; exact h), dif_pos h]
    congr 1
    simp only [proj]
    refine Prod.ext (funext fun j => ?_) (Subtype.ext e3)
    obtain ⟨n, hn⟩ := hτ _ (three_ne j)
    simp only [Pi.add_apply, hn, AddCircle.coe_add]
    have : ((n * (2 * a k) : ℝ) : AddCircle (2 * a k)) = 0 :=
      (AddCircle.coe_eq_zero_iff _).2 ⟨n, by simp [zsmul_eq_mul]⟩
    rw [this, add_zero]
  · rw [dif_neg (by rw [e3]; exact h), dif_neg h]

theorem FwS_transl (k : ℕ) (mu : ℝ) (v : MState k) (p τ : Point) (h3 : τ 3 = 0)
    (hτ : ∀ i : Fin 4, i ≠ 3 → ∃ n : ℤ, τ i = n * (2 * a k)) :
    FwS k mu v (p + τ) = FwS k mu v p := by
  unfold FwS; rw [lift_transl k v p τ h3 hτ]; simp [h3]

theorem FwS_eq_box (k : ℕ) (mu : ℝ) (v : MState k) {p : Point} (hp : p ∈ Q0box k) :
    FwS k mu v p = (rS (p 3)) ^ (-mu) • T268 k v p := by
  have hy := Q0box_y hp
  simp only [FwS, lift, T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, dif_pos hy]

theorem rS_cont : Continuous rS := (rS_contDiff (n := 0)).continuous

theorem FwS_contOn (k : ℕ) (mu : ℝ) (v : MState k) (hd : DifferentiableOn ℝ (lift k v) Slab) :
    ContinuousOn (FwS k mu v) Slab := by
  unfold FwS
  refine ContinuousOn.smul ?_ hd.continuousOn
  refine ContinuousOn.rpow_const ((rS_cont.comp (continuous_apply 3)).continuousOn) ?_
  intro x hx; exact Or.inl (rS_pos hx.1 hx.2).ne'

/-- Cell bound on the closed sub-box (strict window), via accepted `closure_le_pairs`. -/
theorem box_ext {E : Type*} [NormedAddCommGroup E] {k : ℕ} {α β C γ : ℝ} {G : Point → E}
    (hab : α < β) (hα : 0 < α) (hβ : β < 4) (hγ : 0 < γ) (hG : ContinuousOn G Slab)
    (hloc : ∀ p ∈ Box k α β, ∀ q ∈ Box k α β, dist p q < rS (p 3) / 2 →
      ‖G p - G q‖ ≤ C * (dist p q / rS (p 3)) ^ γ) :
    ∀ p ∈ closure (Box k α β), ∀ q ∈ closure (Box k α β), dist p q < rS (p 3) / 2 →
      ‖G p - G q‖ ≤ C * (dist p q / rS (p 3)) ^ γ := by
  intro p hp q hq hpq
  have hsl := fun x (hx : x ∈ closure (Box k α β)) => closure_Box_slab hab hα hβ hx
  have hW : IsOpen {z : Point × Point | dist z.1 z.2 < rS (z.1 3) / 2} := by
    refine isOpen_lt ?_ ?_
    · fun_prop
    · exact (rS_cont.comp ((continuous_apply 3).comp continuous_fst)).div_const _
  have hG' : ContinuousOn G (closure (Box k α β)) := hG.mono hsl
  have hΦ : ContinuousOn (fun z : Point × Point => ‖G z.1 - G z.2‖)
      (closure (Box k α β) ×ˢ closure (Box k α β)) :=
    ((hG'.comp continuousOn_fst (fun z hz => hz.1)).sub
      (hG'.comp continuousOn_snd (fun z hz => hz.2))).norm
  have hΨ : ContinuousOn (fun z : Point × Point => C * (dist z.1 z.2 / rS (z.1 3)) ^ γ)
      (closure (Box k α β) ×ˢ closure (Box k α β)) := by
    refine continuousOn_const.mul (ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr hγ.le))
    refine ContinuousOn.div (continuous_fst.dist continuous_snd).continuousOn
      (rS_cont.comp ((continuous_apply 3).comp continuous_fst)).continuousOn ?_
    intro z hz; have := hsl z.1 hz.1; exact (rS_pos this.1 this.2).ne'
  exact KWHoelder283.closure_le_pairs hW hΦ hΨ (fun z hz => hloc z.1 hz.1.1 z.2 hz.1.2 hz.2)
    (p, q) ⟨⟨hp, hq⟩, hpq⟩

/-- Two legs each bounded by `K` give `2K` (accepted `two_leg` with `γ = 1`, `d = 1`). -/
theorem two_legs_K {E : Type*} [NormedAddCommGroup E] {x m y : E} {K : ℝ} (hK : 0 ≤ K)
    (h1 : ‖x - m‖ ≤ K) (h2 : ‖m - y‖ ≤ K) : ‖x - y‖ ≤ 2 * K := by
  set g : ℝ → E := fun t => if t = 0 then x else if t = 1 then m else y with hg
  have g0 : g 0 = x := by simp [hg]
  have g1 : g 1 = m := by simp [hg]
  have g2 : g 2 = y := by norm_num [hg]
  have k := KWHoelder283.two_leg (g := g) (x := 0) (y := 2) (m := 1) (C := K) (d := 1) (γ := 1)
    zero_le_one hK (by norm_num) (by norm_num) (by rw [g0, g1]; norm_num; exact h1)
    (by rw [g1, g2]; norm_num; exact h2)
  rw [g0, g2] at k; simpa using k


/-- Reduction of every tangential coordinate to `[-a, a)` by an integer translation. -/
theorem reduce (k : ℕ) (p : Point) : ∃ τ : Point, τ 3 = 0 ∧ (∀ i : Fin 4, i ≠ 3 → ∃ n : ℤ, τ i = n * (2 * a k)) ∧
    ∀ i : Fin 4, i ≠ 3 → (p + τ) i ∈ Ico (-a k) (a k) := by
  have hp : (0:ℝ) < 2 * a k := by linarith [a_pos k]
  refine ⟨fun i => if i = 3 then 0 else -((toIcoDiv hp (-a k) (p i) : ℤ) : ℝ) * (2 * a k), by simp,
    fun i hi => ⟨-toIcoDiv hp (-a k) (p i), by simp [hi]⟩, fun i hi => ?_⟩
  have := toIcoMod_mem_Ico hp (-a k) (p i)
  rw [toIcoMod, zsmul_eq_mul] at this
  simp only [Pi.add_apply, if_neg hi]
  constructor <;> linarith [this.1, this.2]

theorem rpow_mono {x d r γ : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hx : 0 ≤ x) (h : x ≤ d) :
    (x / r) ^ γ ≤ (d / r) ^ γ :=
  Real.rpow_le_rpow (div_nonneg hx hr.le) (div_le_div_of_nonneg_right h hr.le) hγ.le

/-- G1, strict window: every `HmuS` element has the slab-wide value bounds with constant `2C`
(`C` the cube-local `HmuG` constant) for pairs with `dist p q < r(p₃)/2`. -/
theorem g1_strict {k : ℕ} {mu : ℝ} {v : MState k} (hv : v ∈ HmuS k mu) :
    ∃ C : ℝ, 0 ≤ C ∧ C0Bound k (1/3) C (fun p => rS (p 3) ^ (-mu) • T268 k v p) ∧
      (∀ p ∈ Slab, ‖FwS k mu v p‖ ≤ C) ∧
      ∀ p ∈ Slab, ∀ q ∈ Slab, dist p q < rS (p 3) / 2 →
        ‖FwS k mu v p - FwS k mu v q‖ ≤ 2 * C * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
  obtain ⟨hd, -, C, hC, hC0, -⟩ := hv
  have hsup := hC0.1
  have hhol := hC0.2
  have hc := FwS_contOn k mu v hd
  have hγ : (0:ℝ) < 1/3 := by norm_num
  have ha3 := a_ge k
  -- cell-local bounds on sub-boxes
  have cell : ∀ α β : ℝ, 0 < α → α < β → β < 4 → ∀ x ∈ Box k α β, ∀ y ∈ Box k α β,
      dist x y < rS (x 3) / 2 → ‖FwS k mu v x - FwS k mu v y‖ ≤ C * (dist x y / rS (x 3)) ^ (1/3 : ℝ) := by
    intro α β h0 hab h4 x hx y hy hxy
    have hx' := Box_sub h0.le h4.le hx
    have hy' := Box_sub h0.le h4.le hy
    rw [FwS_eq_box k mu v hx', FwS_eq_box k mu v hy']
    exact hhol x hx' y hy' hxy.le
  refine ⟨C, hC, hC0, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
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
      (Φ := fun z => ‖FwS k mu v z.1‖) (Ψ := fun _ => C)
      (((hc.mono fun x hx => closure_Box_slab hab h0 h4 hx).comp continuousOn_fst
        (fun z hz => hz.1)).norm) continuousOn_const
      (fun z hz => by
        have hz' := Box_sub h0.le h4.le hz.1.1
        simp only; rw [FwS_eq_box k mu v hz']; exact hsup z.1 hz')
      (p + τ, p + τ) ⟨⟨hmem, hmem⟩, mem_univ _⟩
    simp only at key
    rw [FwS_transl k mu v p τ h3 hτ] at key
    linarith
  · obtain ⟨τ, h3, hτ, hred⟩ := reduce k p
    set p' := p + τ with hp'
    set q' := q + τ with hq'
    have ep : FwS k mu v p' = FwS k mu v p := FwS_transl k mu v p τ h3 hτ
    have eq : FwS k mu v q' = FwS k mu v q := FwS_transl k mu v q τ h3 hτ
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
    have tm : FwS k mu v (m - σ) = FwS k mu v m := by
      rw [sub_eq_add_neg]; exact FwS_transl k mu v m (-σ) hσ3 hσ
    have tq : FwS k mu v (q' - σ) = FwS k mu v q' := by
      rw [sub_eq_add_neg]; exact FwS_transl k mu v q' (-σ) hσ3 hσ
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
    have l1 : ‖FwS k mu v p' - FwS k mu v m‖ ≤ C * (d / r) ^ (1/3 : ℝ) :=
      leg1.trans (mul_le_mul_of_nonneg_left (rpow_mono hγ hr dist_nonneg d1) hC)
    have l2 : ‖FwS k mu v m - FwS k mu v q'‖ ≤ C * (d / r) ^ (1/3 : ℝ) :=
      leg2.trans (mul_le_mul_of_nonneg_left (rpow_mono hγ hr dist_nonneg d2) hC)
    have := two_legs_K K0 l1 l2
    rw [ep, eq] at this
    calc ‖FwS k mu v p - FwS k mu v q‖ ≤ 2 * (C * (d / r) ^ (1/3 : ℝ)) := this
      _ = 2 * C * (d / r) ^ (1/3 : ℝ) := by ring


/-- G1 (value clause of `HmuS2` with constant `2C`): every `HmuS` element with cube-local constant `C`
satisfies 283's slab-wide `C0BoundS (1/3) (2C)` for `FwS k mu v`, the closed window `dist ≤ r/2` included
(limit along the segment `p + t • (q - p)`, `t ↑ 1`). -/
theorem g1 {k : ℕ} {mu : ℝ} {v : MState k} (hv : v ∈ HmuS k mu) :
    ∃ C : ℝ, 0 ≤ C ∧ C0Bound k (1/3) C (fun p => rS (p 3) ^ (-mu) • T268 k v p) ∧
      C0BoundS (1/3) (2 * C) (FwS k mu v) := by
  have hc := FwS_contOn k mu v hv.1
  obtain ⟨C, hC, hC0, hsup, hhol⟩ := g1_strict hv
  refine ⟨C, hC, hC0, fun p hp => (hsup p hp).trans (by linarith), fun p hp q hq hpq => ?_⟩
  set r := rS (p 3)
  have hr : 0 < r := rS_pos hp.1 hp.2
  set d := dist p q
  set qt : ℝ → Point := fun t => p + t • (q - p) with hqt
  have qt3 : ∀ t, qt t 3 = p 3 + t * (q 3 - p 3) := fun t => by simp [qt]
  have dqt : ∀ t, 0 ≤ t → dist p (qt t) = t * d := fun t ht => by
    simp only [qt, dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    rw [← dist_eq_norm, dist_comm]
  have bound : ∀ t ∈ Ioo (0:ℝ) 1, ‖FwS k mu v p - FwS k mu v (qt t)‖ ≤ 2 * C * (d / r) ^ (1/3 : ℝ) := by
    intro t ht
    have hs : qt t ∈ Slab := by
      constructor <;> rw [qt3] <;> nlinarith [hp.1, hp.2, hq.1, hq.2, ht.1, ht.2]
    have hlt : dist p (qt t) < r / 2 := by
      rw [dqt t ht.1.le]
      have : t * d ≤ t * (r / 2) := mul_le_mul_of_nonneg_left hpq ht.1.le
      nlinarith [ht.2]
    refine (hhol p hp (qt t) hs hlt).trans ?_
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
  have hcq : ContinuousAt (FwS k mu v) q := hc.continuousAt (Slab_open.mem_nhds hq)
  have hL : Tendsto (fun t => ‖FwS k mu v p - FwS k mu v (qt t)‖) (𝓝[<] (1:ℝ))
      (𝓝 ‖FwS k mu v p - FwS k mu v q‖) :=
    ((hcq.tendsto.comp hT).const_sub _).norm
  refine le_of_tendsto hL ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with t ht1 ht0
  exact bound t ⟨ht0, ht1⟩

/-- Consumer-facing form: every `HmuS` element satisfies the value clause of `HmuS2`. -/
theorem g1_value_clause {k : ℕ} {mu : ℝ} {v : MState k} (hv : v ∈ HmuS k mu) :
    ∃ C : ℝ, 0 ≤ C ∧ C0BoundS (1/3) C (FwS k mu v) := by
  obtain ⟨C, hC, -, h⟩ := g1 hv
  exact ⟨2 * C, by linarith, h⟩


theorem C0BoundS_mono {E : Type*} [NormedAddCommGroup E] {γ C C' : ℝ} {f : Point → E} (_hγ : 0 ≤ γ)
    (hCC : C ≤ C') (h : C0BoundS γ C f) : C0BoundS γ C' f :=
  ⟨fun p hp => (h.1 p hp).trans hCC, fun p hp q hq hpq => (h.2 p hp q hq hpq).trans
    (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (div_nonneg dist_nonneg
      (rS_pos hp.1 hp.2).le) _))⟩

/-- G2, stated exactly (NOT proved here): the derivative clause of `HmuS2` for every `HmuS` element. -/
def G2Prop (k : ℕ) (mu : ℝ) : Prop :=
  ∀ v ∈ HmuS k mu, ∃ C : ℝ, 0 ≤ C ∧
    ∀ i : Fin 4, C0BoundS (1/3) C (fun p => rS (p 3) • fderiv ℝ (FwS k mu v) p (Pi.single i 1))

/-- With G1 proved, card (i) reduces exactly to `G2Prop`. -/
theorem HmuS_sub_HmuS2_of_G2 {k : ℕ} {mu : ℝ} (hG2 : G2Prop k mu) : HmuS k mu ⊆ HmuS2 k mu := by
  intro v hv
  obtain ⟨C1, hC1, h1⟩ := g1_value_clause hv
  obtain ⟨C2, hC2, h2⟩ := hG2 v hv
  have hγ : (0:ℝ) ≤ 1/3 := by norm_num
  exact ⟨hv, max C1 C2, le_max_of_le_left hC1, C0BoundS_mono hγ (le_max_left _ _) h1,
    fun i => C0BoundS_mono hγ (le_max_right _ _) (h2 i)⟩

/-- Converse direction of the reduction: card (i) implies `G2Prop` (so `G2Prop` is exactly the gap). -/
theorem G2_of_HmuS_sub_HmuS2 {k : ℕ} {mu : ℝ} (h : HmuS k mu ⊆ HmuS2 k mu) : G2Prop k mu := by
  intro v hv
  obtain ⟨-, C, hC, -, hd⟩ := h hv
  exact ⟨C, hC, hd⟩

end KWG1305S
