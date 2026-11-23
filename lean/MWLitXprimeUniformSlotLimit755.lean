import XprimeNorm295
import X1Limit358
import FprimeLimit261
set_option autoImplicit false
open Set Filter
open scoped Topology
open KWTargetPerturbation
namespace MWLitXprimeUniformSlotLimit755

/-! Job mwlit-x2a-755-eb94c1 (MW-LIT-L3B-Y4-XPRIME-X2A-UNIFORM-SLOT-LIMIT-Lean), contract 752 unit X2a.
At k = mu = 0, gamma = 1/3, period 6, rho(y) = y, Q = Q0box 0: for an `Nx`-Cauchy sequence in the installed
295 metric, the five chart slots (value and four `RhoD`) converge uniformly on `Q0box 0` to their explicit
`tailLimSt` limits, and one constant bounds all five limits (via accepted `KWXprimeX1358.x1_limit`).
No identification `gLim = RhoD uLim`, no Slab extension, no trace, no quotient member. -/

noncomputable def uLim (q : ℕ → KWXprimeU1.Xprime) (p : Point) : KWFmu370.St :=
  KWFprimeLimit261.tailLimSt (fun n => KWHmu396.Tq 0 0 (q n).val p)

noncomputable def gLim (q : ℕ → KWXprimeU1.Xprime) (i : Fin 4) (p : Point) : KWFmu370.St :=
  KWFprimeLimit261.tailLimSt (fun n => KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (q n).val) i p)

/-- The value slot is additive pointwise (`Tq 0 0` is `ℝ`-linear). -/
theorem Tq_add_pt (r s : KWXprimeU1.Xprime) (p : Point) :
    KWHmu396.Tq 0 0 (r + s).val p = KWHmu396.Tq 0 0 r.val p + KWHmu396.Tq 0 0 s.val p := by
  rw [KWXprimeU1.Xprime_add_val, map_add, Pi.add_apply]

/-- The four derivative slots are additive on the open cell (C1 witnesses, `RhoD_add` on `Slab ⊇ Q0box 0`). -/
theorem RhoD_Tq_add (r s : KWXprimeU1.Xprime) (i : Fin 4) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (r + s).val) i p =
      KWXprimeU1.RhoD (KWHmu396.Tq 0 0 r.val) i p + KWXprimeU1.RhoD (KWHmu396.Tq 0 0 s.val) i p := by
  obtain ⟨u, hu, hur, -⟩ := KWXprimeNorm295.wit r
  obtain ⟨v, hv, hvs, -⟩ := KWXprimeNorm295.wit s
  have huv : EqOn (u + v) (KWHmu396.Tq 0 0 (r + s).val) (KWMW268.Q0box 0) := by
    intro x hx
    rw [Tq_add_pt, Pi.add_apply, hur hx, hvs hx]
  rw [← KWXprimeCore292.RhoD_congr huv i hp, ← KWXprimeCore292.RhoD_congr hur i hp,
    ← KWXprimeCore292.RhoD_congr hvs i hp]
  exact KWXprimeU1.RhoD_add hu hv i (KWXprimeU1.Q_sub_slab hp)

/-- The V part of `Nx` dominates the value slot on the open cell. -/
theorem norm_Tq_le (r : KWXprimeU1.Xprime) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    ‖KWHmu396.Tq 0 0 r.val p‖ ≤ KWXprimeCore292.Nx r := by
  have h1 := KWXprimeX1358.test_V_le_NN (KWXprimeCore292.val_bdd r)
    (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
  have h3 : 0 ≤ ∑ i : Fin 4, KWFprime255.NN (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 r.val) i) :=
    Finset.sum_nonneg fun i _ => KWXprimeX1358.NN_nonneg_raw (KWXprimeCore292.der_bdd r i)
  unfold KWXprimeCore292.Nx
  linarith

/-- The V part of `Nx` dominates each derivative slot on the open cell. -/
theorem norm_RhoD_le (r : KWXprimeU1.Xprime) (i : Fin 4) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    ‖KWXprimeU1.RhoD (KWHmu396.Tq 0 0 r.val) i p‖ ≤ KWXprimeCore292.Nx r := by
  have h1 := KWXprimeX1358.test_V_le_NN (KWXprimeCore292.der_bdd r i)
    (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
  have h0 := KWXprimeX1358.NN_nonneg_raw (KWXprimeCore292.val_bdd r)
  have hs : KWFprime255.NN (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 r.val) i) ≤
      ∑ j : Fin 4, KWFprime255.NN (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 r.val) j) :=
    Finset.single_le_sum (f := fun j => KWFprime255.NN (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 r.val) j))
      (fun j _ => KWXprimeX1358.NN_nonneg_raw (KWXprimeCore292.der_bdd r j)) (Finset.mem_univ i)
  unfold KWXprimeCore292.Nx
  linarith

/-- Contract residual, value slot: the slot difference is bounded by `Nx (q m - q n) = dist (q m) (q n)`. -/
theorem Tq_diff_le (q : ℕ → KWXprimeU1.Xprime) (m n : ℕ) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    ‖KWHmu396.Tq 0 0 (q m).val p - KWHmu396.Tq 0 0 (q n).val p‖ ≤ KWXprimeCore292.Nx (q m - q n) := by
  have h := Tq_add_pt (q m - q n) (q n) p
  rw [sub_add_cancel (q m) (q n)] at h
  rw [h, add_sub_cancel_right]
  exact norm_Tq_le _ hp

/-- Contract residual, derivative slots. -/
theorem RhoD_diff_le (q : ℕ → KWXprimeU1.Xprime) (i : Fin 4) (m n : ℕ) {p : Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    ‖KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (q m).val) i p - KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (q n).val) i p‖ ≤
      KWXprimeCore292.Nx (q m - q n) := by
  have h := RhoD_Tq_add (q m - q n) (q n) i hp
  rw [sub_add_cancel (q m) (q n)] at h
  rw [h, add_sub_cancel_right]
  exact norm_RhoD_le _ i hp

/-- The literal Cauchy hypothesis, read through the installed metric (`KWXprimeNorm295.dist_eq`). -/
theorem cauchy_Nx {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, KWXprimeCore292.Nx (q m - q n) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hq ε hε
  exact ⟨N, fun m hm n hn => by rw [← KWXprimeNorm295.dist_eq]; exact hN m hm n hn⟩

/-- Any slot sequence dominated by the Cauchy differences converges pointwise and uniformly on `Q0box 0`
to its explicit `tailLimSt` limit (`KWFprimeLimit261.tailLimSt_eq`). -/
theorem slot_limit {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) (F : ℕ → Point → KWFmu370.St)
    (hF : ∀ m n, ∀ p ∈ KWMW268.Q0box 0, ‖F m p - F n p‖ ≤ KWXprimeCore292.Nx (q m - q n)) :
    (∀ p ∈ KWMW268.Q0box 0, Tendsto (fun n => F n p) atTop
      (𝓝 (KWFprimeLimit261.tailLimSt (fun n => F n p)))) ∧
    TendstoUniformlyOn F (fun p => KWFprimeLimit261.tailLimSt (fun n => F n p)) atTop
      (KWMW268.Q0box 0) := by
  have hpt : ∀ p ∈ KWMW268.Q0box 0, Tendsto (fun n => F n p) atTop
      (𝓝 (KWFprimeLimit261.tailLimSt (fun n => F n p))) := by
    intro p hp
    have hc : CauchySeq fun n => F n p := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := cauchy_Nx hq ε hε
      exact ⟨N, fun m hm n hn => by
        rw [dist_eq_norm]; exact (hF m n p hp).trans_lt (hN m hm n hn)⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    rw [KWFprimeLimit261.tailLimSt_eq hx]
    exact hx
  refine ⟨hpt, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := cauchy_Nx hq (ε / 2) (half_pos hε)
  refine eventually_atTop.2 ⟨N, fun n hn p hp => ?_⟩
  have ht : Tendsto (fun m => ‖F n p - F m p‖) atTop
      (𝓝 ‖F n p - KWFprimeLimit261.tailLimSt (fun k => F k p)‖) :=
    ((hpt p hp).const_sub _).norm
  have hle : ‖F n p - KWFprimeLimit261.tailLimSt (fun k => F k p)‖ ≤ ε / 2 :=
    le_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm => ((hF n m p hp).trans_lt (hN n hn m hm)).le⟩)
  rw [dist_comm, dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

/-- The five chart slots of a member, in the `Fin 5` layout of `KWXprimeX1358.x1_limit`. -/
noncomputable def slots (r : KWXprimeU1.Xprime) : Fin 5 → Point → KWFmu370.St :=
  Fin.cons (KWHmu396.Tq 0 0 r.val) (fun i => KWXprimeU1.RhoD (KWHmu396.Tq 0 0 r.val) i)

/-- The five limit slots. -/
noncomputable def limSlots (q : ℕ → KWXprimeU1.Xprime) : Fin 5 → Point → KWFmu370.St :=
  Fin.cons (uLim q) (gLim q)

theorem sum_slots (r : KWXprimeU1.Xprime) :
    ∑ j : Fin 5, KWFprime255.NN (slots r j) = KWXprimeCore292.Nx r := by
  rw [Fin.sum_univ_succ]
  simp only [slots, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem bdd_slots (r : KWXprimeU1.Xprime) (j : Fin 5) :
    BddAbove (KWFprime255.VSet (slots r j)) ∧ BddAbove (KWFprime255.HSet (slots r j)) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [slots, Fin.cons_zero] using KWXprimeCore292.val_bdd r
  · simpa only [slots, Fin.cons_succ] using KWXprimeCore292.der_bdd r i

/-- Review 752 F3: `NN F ≤ B` (with finite test sets) gives `RhoBound B F`, since `0` is in both test sets. -/
theorem rho_of_NN_le {F : Point → KWFmu370.St} {B : ℝ} (hB : 0 ≤ B)
    (hb : BddAbove (KWFprime255.VSet F) ∧ BddAbove (KWFprime255.HSet F)) (h : KWFprime255.NN F ≤ B) :
    KWFprime255.RhoBound B F := by
  refine ⟨fun p hp => ?_, fun p hp p' hp' hd => ?_⟩
  · exact (KWXprimeX1358.test_V_le_NN hb (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)).trans h
  · rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist p p') with h0 | h0
    · rw [dist_eq_zero.1 h0.symm, sub_self, norm_zero]
      exact mul_nonneg hB (Real.rpow_nonneg (div_nonneg dist_nonneg (KWFprime255.pos3 hp').le) _)
    · have hpos : 0 < (dist p p' / p 3) ^ (1/3 : ℝ) :=
        Real.rpow_pos_of_pos (div_pos h0 (KWFprime255.pos3 hp)) _
      have h1 := (KWXprimeX1358.test_H_le_NN hb
        (Set.mem_insert_of_mem _ ⟨p, hp, p', hp', h0, hd, rfl⟩)).trans h
      rw [div_le_iff₀ hpos] at h1
      exact h1

theorem x2a_uniform_slot_limit {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    TendstoUniformlyOn (fun n => KWHmu396.Tq 0 0 (q n).val) (uLim q) Filter.atTop (KWMW268.Q0box 0) ∧
    (∀ i : Fin 4, TendstoUniformlyOn
      (fun n => KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (q n).val) i) (gLim q i) Filter.atTop (KWMW268.Q0box 0)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ KWFprime255.RhoBound M (uLim q) ∧
      ∀ i : Fin 4, KWFprime255.RhoBound M (gLim q i) := by
  have hU := slot_limit hq (fun n => KWHmu396.Tq 0 0 (q n).val) (fun m n p hp => Tq_diff_le q m n hp)
  have hG := fun i : Fin 4 => slot_limit hq (fun n => KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (q n).val) i)
    (fun m n p hp => RhoD_diff_le q i m n hp)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hq.isBounded_range
  have hM : ∀ n, ∑ j : Fin 5, KWFprime255.NN (slots (q n) j) ≤ max B 0 := fun n => by
    rw [sum_slots, ← KWXprimeNorm295.norm_eq]
    exact (hB _ ⟨n, rfl⟩).trans (le_max_left _ _)
  have hlim : ∀ j p, p ∈ KWMW268.Q0box 0 →
      Tendsto (fun n => slots (q n) j p) atTop (𝓝 (limSlots q j p)) := by
    intro j p hp
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [slots, limSlots, Fin.cons_zero, uLim] using hU.1 p hp
    · simpa only [slots, limSlots, Fin.cons_succ, gLim] using (hG i).1 p hp
  obtain ⟨hbb, hsum⟩ := KWXprimeX1358.x1_limit (fun n => slots (q n)) (limSlots q) (max B 0)
    (le_max_right _ _) (fun n j => bdd_slots (q n) j) hM hlim
  have hr : ∀ j, KWFprime255.RhoBound (max B 0) (limSlots q j) := fun j =>
    rho_of_NN_le (le_max_right _ _) (hbb j)
      ((Finset.single_le_sum (f := fun k => KWFprime255.NN (limSlots q k))
        (fun k _ => KWXprimeX1358.NN_nonneg_raw (hbb k)) (Finset.mem_univ j)).trans hsum)
  refine ⟨hU.2, fun i => (hG i).2, max B 0, le_max_right _ _, ?_, fun i => ?_⟩
  · simpa only [limSlots, Fin.cons_zero] using hr 0
  · simpa only [limSlots, Fin.cons_succ] using hr i.succ

end MWLitXprimeUniformSlotLimit755
