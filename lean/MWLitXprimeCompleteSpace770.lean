import MWLitXprimePeriodicSlabExtension766
import Consumer368
import XSum391
set_option autoImplicit false
noncomputable section
namespace MWLitXprimeCompleteSpace770

open Set Filter
open scoped Topology
open KWTargetPerturbation MWLitXprimeUniformSlotLimit755

/-- Each of the five slots is additive on the open cell, so the slots of a difference are differences of slots. -/
theorem slots_sub_pt (r s : KWXprimeU1.Xprime) (j : Fin 5) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    slots (r - s) j p = slots r j p - slots s j p := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [slots, Fin.cons_zero]
    have h := Tq_add_pt (r - s) s p
    rw [sub_add_cancel] at h
    exact eq_sub_iff_add_eq.2 h.symm
  · simp only [slots, Fin.cons_succ]
    have h := RhoD_Tq_add (r - s) s i hp
    rw [sub_add_cancel] at h
    exact eq_sub_iff_add_eq.2 h.symm

/-- Slot agreement: a member whose chart field equals the X3a field `U` on `Q0box 0` has the X2a limit slots there. -/
theorem slots_eq_limSlots {q : ℕ → KWXprimeU1.Xprime} {U : Point → KWFmu370.St}
    (hU : Set.EqOn U (uLim q) (KWMW268.Q0box 0))
    (hG : ∀ i : Fin 4, Set.EqOn (KWXprimeU1.RhoD U i) (gLim q i) (KWMW268.Q0box 0))
    (r : KWXprimeU1.Xprime) (hr : Set.EqOn (KWHmu396.Tq 0 0 r.val) U (KWMW268.Q0box 0))
    (j : Fin 5) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    slots r j p = limSlots q j p := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [slots, limSlots, Fin.cons_zero]
    exact (hr hp).trans (hU hp)
  · simp only [slots, limSlots, Fin.cons_succ]
    exact (KWXprimeCore292.RhoD_congr hr i hp).trans (hG i hp)

/-- X3a-ii then X4: a member of the carrier whose five slots are the X2a limit slots on `Q0box 0`. -/
theorem exists_limit_member {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    ∃ r : KWXprimeU1.Xprime, ∀ j : Fin 5, ∀ p ∈ KWMW268.Q0box 0, slots r j p = limSlots q j p := by
  obtain ⟨U, hreg, hper, hU, hG, htr, hb⟩ :=
    MWLitXprimePeriodicSlabExtension766.x3a_periodic_slab_extension hq
  obtain ⟨v, hv, hX⟩ := KWX4Consumer368.candidate_for_X5 U hreg hper htr hb
  have hr : Set.EqOn (KWHmu396.Tq 0 0 (KWHmu396.mkH 0 0 v)) U (KWMW268.Q0box 0) := by
    intro x hx
    rw [KWHmu396.Tq_mk]
    exact hv hx
  exact ⟨(⟨KWHmu396.mkH 0 0 v, hX⟩ : {r : KWHmu396.HmuQ 0 0 // KWXprimeU1.XPred r}),
    fun j p hp => slots_eq_limSlots hU hG _ hr j hp⟩

/-- Pointwise slot convergence on `Q0box 0` (from the X2a uniform limits). -/
theorem slots_tendsto {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) (j : Fin 5) {p : Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    Tendsto (fun m => slots (q m) j p) atTop (𝓝 (limSlots q j p)) := by
  have hx2a := x2a_uniform_slot_limit hq
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [slots, limSlots, Fin.cons_zero] using hx2a.1.tendsto_at hp
  · simpa only [slots, limSlots, Fin.cons_succ] using (hx2a.2.1 i).tendsto_at hp

/-- X1 on the shifted difference slots `m ↦ slots (q n - q (m + N))`: the limit member is `ε/2`-close in `Nx`. -/
theorem Nx_sub_limit_le {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) (r : KWXprimeU1.Xprime)
    (hr : ∀ j : Fin 5, ∀ p ∈ KWMW268.Q0box 0, slots r j p = limSlots q j p)
    {B : ℝ} (hB : 0 ≤ B) (N n : ℕ) (hN : ∀ m, KWXprimeCore292.Nx (q n - q (m + N)) ≤ B) :
    KWXprimeCore292.Nx (q n - r) ≤ B := by
  have hx1 := KWXprimeX1358.x1_limit (fun m => slots (q n - q (m + N))) (slots (q n - r)) B hB
    (fun m j => bdd_slots _ j)
    (fun m => (sum_slots _).trans_le (hN m))
    (fun j p hp => by
      rw [slots_sub_pt (q n) r j hp, hr j p hp]
      have h := (tendsto_add_atTop_iff_nat N).2 (slots_tendsto hq j hp)
      exact ((tendsto_const_nhds (x := slots (q n) j p)).sub h).congr
        fun m => (slots_sub_pt (q n) (q (m + N)) j hp).symm)
  exact (sum_slots _).symm.trans_le hx1.2

/-- X5 (contract 752 Unit 4): every Cauchy sequence in the 295-installed Nx metric on the corrected carrier converges. -/
theorem tendsto_qLim {q : ℕ → KWXprimeU1.Xprime} (hq : CauchySeq q) :
    ∃ q_inf : KWXprimeU1.Xprime, Filter.Tendsto q Filter.atTop (nhds q_inf) := by
  obtain ⟨r, hr⟩ := exists_limit_member hq
  refine ⟨r, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := cauchy_Nx hq (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have h := Nx_sub_limit_le hq r hr (half_pos hε).le N n
    (fun m => (hN n hn (m + N) (Nat.le_add_left N m)).le)
  rw [KWXprimeNorm295.dist_eq]
  exact h.trans_lt (half_lt_self hε)

noncomputable instance instCompleteSpaceXprime : CompleteSpace KWXprimeU1.Xprime := by
  exact Metric.complete_of_cauchySeq_tendsto fun _ hq => tendsto_qLim hq

/-- The literal wrapper projection is an isometry onto the 295 carrier: both distances are `Nx` of the difference. -/
noncomputable def xsumIsometryEquiv : KWXSum391.XSum ≃ᵢ KWXprimeU1.Xprime where
  toFun w := w.toLiteral
  invFun r := KWXSum391.XSum.mk r
  left_inv w := KWXSum391.constructor_projection w
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

noncomputable instance instCompleteSpaceXSum : CompleteSpace KWXSum391.XSum := by
  exact xsumIsometryEquiv.completeSpace

/-! ### Instance pinning. In this import context (`XSum391` loads `Install371`), instance search on
`KWXprimeU1.Xprime` finds `KWXNorm371.instNormedAddCommGroupXprime371` (declared on the `abbrev`
`KWXNorm371.Xprime`). It is definitionally the pinned 295 structure, so the skeleton's `CauchySeq`, `nhds` and
`CompleteSpace` are the 295-installed `Nx` metric; the two corollaries below state this explicitly. -/

/-- The inferred structure on the carrier is the 295-installed `Nx` structure (kernel `rfl`). -/
theorem inferred_eq_295 :
    (inferInstance : NormedAddCommGroup KWXprimeU1.Xprime) = KWXprimeNorm295.instNormedAddCommGroupXprime := rfl

/-- The 371 structure (the one instance search returns here) is definitionally the 295 structure. -/
theorem instance371_eq_295 :
    (KWXNorm371.instNormedAddCommGroupXprime371 : NormedAddCommGroup KWXprimeU1.Xprime) =
      KWXprimeNorm295.instNormedAddCommGroupXprime := rfl

/-- Completeness at the explicitly named 295 uniform structure. -/
theorem completeSpace_295 :
    @CompleteSpace KWXprimeU1.Xprime
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ KWXprimeNorm295.instNormedAddCommGroupXprime))) :=
  instCompleteSpaceXprime

/-- Convergence at the explicitly named 295 metric: every 295-Cauchy sequence converges in the 295 metric. -/
theorem tendsto_qLim_295 {q : ℕ → KWXprimeU1.Xprime}
    (hq : @CauchySeq KWXprimeU1.Xprime ℕ
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedAddCommGroup.toPseudoMetricSpace _
        (@NormedAddCommGroup.toSeminormedAddCommGroup _ KWXprimeNorm295.instNormedAddCommGroupXprime))) _ q) :
    ∃ q_inf : KWXprimeU1.Xprime, Filter.Tendsto q Filter.atTop
      (@nhds KWXprimeU1.Xprime (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
        (@SeminormedAddCommGroup.toPseudoMetricSpace _
          (@NormedAddCommGroup.toSeminormedAddCommGroup _ KWXprimeNorm295.instNormedAddCommGroupXprime)))) q_inf) :=
  tendsto_qLim hq

end MWLitXprimeCompleteSpace770
