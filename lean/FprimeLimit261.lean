import FprimeWY257
/-! Job fprime-limit-261-524fc8 (MW-LIT-L3B-Y4-FPRIME-LIMIT-Lean), 703 P4 analytic core.
For an `Nf`-Cauchy sequence `q : ℕ → Fprime` (installed norm of 257): the explicit coordinatewise tail limit
`sInf_N sSup_{j ≥ N}` of the normalized fields `yField (q n)`, its uniform convergence on `Q0box 0`, and its
`RhoBound` with the Cauchy norm bound. No limit/completeness premise; no `choose` in data. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWFprimeLimit261
open Filter Topology KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 KWFprime255 KWFprime257

/-- 703 T10 tail formula for a real sequence: `sInf_N sSup_{j ≥ N} a j`. -/
def tailLim (a : ℕ → ℝ) : ℝ := sInf (Set.range fun N : ℕ => sSup (a '' Set.Ici N))

/-- Tail limit law: for a convergent real sequence, the tail formula is its limit. -/
theorem tailLim_eq {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) : tailLim a = L := by
  have hbdd : BddAbove (Set.range a) := (Metric.isBounded_range_of_tendsto a h).bddAbove
  have hT : ∀ N, BddAbove (a '' Set.Ici N) := fun N => hbdd.mono (Set.image_subset_range _ _)
  have hne : ∀ N, (a '' Set.Ici N).Nonempty := fun N => ⟨a N, N, Set.left_mem_Ici, rfl⟩
  have hev : ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) ε hε
    exact ⟨N, fun n hn => (le_of_lt (by simpa [Real.dist_eq] using hN n hn))⟩
  -- every tail sup is ≥ L - ε
  have hlow : ∀ ε > 0, ∀ N, L - ε ≤ sSup (a '' Set.Ici N) := by
    intro ε hε N
    obtain ⟨N1, hN1⟩ := hev ε hε
    have h1 := hN1 (max N N1) (le_max_right _ _)
    have h2 : a (max N N1) ≤ sSup (a '' Set.Ici N) :=
      le_csSup (hT N) ⟨max N N1, Set.mem_Ici.2 (le_max_left _ _), rfl⟩
    have := (abs_le.1 h1).1
    linarith
  have hbelow : BddBelow (Set.range fun N : ℕ => sSup (a '' Set.Ici N)) :=
    ⟨L - 1, by rintro _ ⟨N, rfl⟩; exact hlow 1 one_pos N⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N1, hN1⟩ := hev ε hε
    have hs : sSup (a '' Set.Ici N1) ≤ L + ε := by
      refine csSup_le (hne N1) ?_
      rintro _ ⟨n, hn, rfl⟩
      have := (abs_le.1 (hN1 n hn)).2
      linarith
    exact (csInf_le hbelow ⟨N1, rfl⟩).trans hs
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have : L - ε ≤ tailLim a := le_csInf (Set.range_nonempty _) (by rintro _ ⟨N, rfl⟩; exact hlow ε hε N)
    linarith

/-- Coordinatewise tail limit on `St = Fields × Fields` (`Fields = Fin 4 → Fin 3 → ℝ`). -/
def tailLimSt (s : ℕ → St) : St :=
  (fun i j => tailLim (fun n => (s n).1 i j), fun i j => tailLim (fun n => (s n).2 i j))

theorem tailLimSt_eq {s : ℕ → St} {x : St} (h : Tendsto s atTop (𝓝 x)) : tailLimSt s = x := by
  have h1 : ∀ i j, Tendsto (fun n => (s n).1 i j) atTop (𝓝 (x.1 i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto x).comp h) i) j
  have h2 : ∀ i j, Tendsto (fun n => (s n).2 i j) atTop (𝓝 (x.2 i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto x).comp h) i) j
  refine Prod.ext ?_ ?_
  · funext i j; exact tailLim_eq (h1 i j)
  · funext i j; exact tailLim_eq (h2 i j)

/-- The explicit normalized limit field `g` (703 T10), at every point of `Point`. -/
def gLim (q : ℕ → Fprime) (p : Point) : St := tailLimSt (fun n => yField (q n) p)

theorem yField_sub (q r : Fprime) : yField (q - r) = yField q - yField r := by
  rw [sub_eq_add_neg, yField_add, ← neg_one_smul ℝ r, yField_smul, neg_one_smul, sub_eq_add_neg]

/-- The V part of `Nf` dominates every value on the open cell. -/
theorem norm_yField_le (q : Fprime) {p : Point} (hp : p ∈ Q0box 0) : ‖yField q p‖ ≤ Nf q := by
  have h1 : ‖yField q p‖ ≤ sSup (VSet (yField q)) :=
    le_csSup (Nf_bdd q).1 (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
  have h2 := sSup_HSet_nonneg (Nf_bdd q).2
  unfold Nf NN; linarith

/-- The H part of `Nf` dominates every scale-y Hoelder quotient. -/
theorem hoelder_yField_le (q : Fprime) {p p' : Point} (hp : p ∈ Q0box 0) (hp' : p' ∈ Q0box 0)
    (hd : dist p p' ≤ p 3 / 2) :
    ‖yField q p - yField q p'‖ ≤ Nf q * (dist p p' / p 3) ^ (1/3 : ℝ) := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p p') with h0 | h0
  · rw [dist_eq_zero.1 h0.symm, sub_self, norm_zero]
    exact mul_nonneg (Nf_nonneg q) (Real.rpow_nonneg (div_nonneg dist_nonneg (pos3 hp').le) _)
  · have hpos : 0 < (dist p p' / p 3) ^ (1/3 : ℝ) := Real.rpow_pos_of_pos (div_pos h0 (pos3 hp)) _
    have h1 : ‖yField q p - yField q p'‖ / (dist p p' / p 3) ^ (1/3 : ℝ) ≤ sSup (HSet (yField q)) :=
      le_csSup (Nf_bdd q).2 (Set.mem_insert_of_mem _ ⟨p, hp, p', hp', h0, hd, rfl⟩)
    have h2 := sSup_VSet_nonneg (Nf_bdd q).1
    have h3 : sSup (HSet (yField q)) ≤ Nf q := by unfold Nf NN; linarith
    rw [div_le_iff₀ hpos] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h3 hpos.le)

/-- The literal Cauchy hypothesis, read through the installed norm (`dist_eq_Nf`). -/
theorem cauchy_Nf {q : ℕ → Fprime} (hq : CauchySeq q) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, Nf (q m - q n) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hq ε hε
  exact ⟨N, fun m hm n hn => by rw [← dist_eq_Nf]; exact hN m hm n hn⟩

/-- Pointwise Cauchy on the open cell. -/
theorem cauchy_pt {q : ℕ → Fprime} (hq : CauchySeq q) {p : Point} (hp : p ∈ Q0box 0) :
    CauchySeq fun n => yField (q n) p := by
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := cauchy_Nf hq ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm, ← Pi.sub_apply, ← yField_sub]
  exact (norm_yField_le _ hp).trans_lt (hN m hm n hn)

/-- Pointwise limit law on the open cell: the explicit tail formula is the limit. -/
theorem tendsto_gLim {q : ℕ → Fprime} (hq : CauchySeq q) {p : Point} (hp : p ∈ Q0box 0) :
    Tendsto (fun n => yField (q n) p) atTop (𝓝 (gLim q p)) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchy_pt hq hp)
  have : gLim q p = x := tailLimSt_eq hx
  rw [this]; exact hx

/-- Uniform rate on the open cell. -/
theorem gLim_rate {q : ℕ → Fprime} (hq : CauchySeq q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ p ∈ Q0box 0, ‖yField (q n) p - gLim q p‖ ≤ ε := by
  obtain ⟨N, hN⟩ := cauchy_Nf hq ε hε
  refine ⟨N, fun n hn p hp => ?_⟩
  have ht : Tendsto (fun m => ‖yField (q n) p - yField (q m) p‖) atTop (𝓝 ‖yField (q n) p - gLim q p‖) :=
    ((tendsto_gLim hq hp).const_sub _).norm
  refine le_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
  rw [← Pi.sub_apply, ← yField_sub]
  exact ((norm_yField_le _ hp).trans_lt (hN n hn m hm)).le

/-- PRIMARY (uniform-limit clause): the normalized fields converge uniformly on `Q0box 0` to `gLim q`. -/
theorem tendstoUniformlyOn_gLim {q : ℕ → Fprime} (hq : CauchySeq q) :
    TendstoUniformlyOn (fun n => yField (q n)) (gLim q) atTop (Q0box 0) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := gLim_rate hq (half_pos hε)
  refine eventually_atTop.2 ⟨N, fun n hn p hp => ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (hN n hn p hp).trans_lt (half_lt_self hε)

/-- The Cauchy norm bound `M`. -/
theorem cauchy_bound {q : ℕ → Fprime} (hq : CauchySeq q) : ∃ M, 0 ≤ M ∧ ∀ n, Nf (q n) ≤ M := by
  obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le.1 hq.isBounded_range)
  refine ⟨max M 0, le_max_right _ _, fun n => ?_⟩
  rw [← norm_eq_Nf]; exact (hM _ ⟨n, rfl⟩).trans (le_max_left _ _)

/-- `RhoBound M g` for the limit field, with the Cauchy norm bound `M`. -/
theorem rho_gLim {q : ℕ → Fprime} (hq : CauchySeq q) {M : ℝ} (hM : ∀ n, Nf (q n) ≤ M) :
    RhoBound M (gLim q) := by
  refine ⟨fun p hp => ?_, fun p hp p' hp' hd => ?_⟩
  · exact le_of_tendsto (tendsto_gLim hq hp).norm
      (Eventually.of_forall fun n => (norm_yField_le _ hp).trans (hM n))
  · have ht := ((tendsto_gLim hq hp).sub (tendsto_gLim hq hp')).norm
    refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
    exact (hoelder_yField_le _ hp hp' hd).trans
      (mul_le_mul_of_nonneg_right (hM n) (Real.rpow_nonneg (div_nonneg dist_nonneg (pos3 hp).le) _))

/-- The raw state `U`: canonical-chart evaluation of `f = g / y` (face value `0⁻¹ • _ = 0`). -/
def Ulim (q : ℕ → Fprime) : MPt 0 → St := fun m => ((m.2 : ℝ))⁻¹ • gLim q (chart 0 m)

/-- Chart theorem for `U` on the open cell. -/
theorem TV_Ulim (q : ℕ → Fprime) {p : Point} (hp : p ∈ Q0box 0) :
    TV 0 St (Ulim q) p = (p 3)⁻¹ • gLim q p := by
  simp only [TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, Ulim, KWMW268N.chart_proj 0 hp]; rfl

end KWFprimeLimit261
