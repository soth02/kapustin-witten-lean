import QlimLimit261
/-! Job fprime-limit-261-524fc8: reduction of the frozen GAP `PerGap` (torus descent) to the quotient-free
box-to-slab bound `BoxToSlab`. The FPred witnesses of the `q n` are taken inside this proof (choice in a proof);
the limit representative is the same tail formula `tailLimSt` applied on `Slab`. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWFprimeLimit261
open Filter Topology KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 KWFprime255 KWFprime257

/-- Quotient-free residual: a continuous period-6 field on `Slab` bounded by `ε` on the open cell is bounded by
`ε` on all of `Slab` (period reduction plus continuity at the seams `x_i ≡ 3 mod 6`). -/
def BoxToSlab : Prop := ∀ (h : Point → St) (ε : ℝ), ContinuousOn h Slab → PeriodicInterior 0 h →
    (∀ p ∈ Q0box 0, ‖h p‖ ≤ ε) → ∀ p ∈ Slab, ‖h p‖ ≤ ε

theorem perGap_of_boxToSlab (hB : BoxToSlab) {q : ℕ → Fprime} (hq : CauchySeq q) : PerGap hq := by
  have hw : ∀ n, ∃ f : Point → St, ContinuousOn f Slab ∧ PeriodicInterior 0 f ∧
      Set.EqOn f (TVq 0 St (1/3) 0 (q n).val.val) (Q0box 0) := fun n => by
    obtain ⟨f, hf, hfp, hfe, -⟩ := (q n).2; exact ⟨f, hf, hfp, hfe⟩
  choose f hf hfp hfe using hw
  let F : ℕ → Point → St := fun n p => p 3 • f n p
  have hFc : ∀ n, ContinuousOn (F n) Slab := fun n => (continuous_apply 3).continuousOn.smul (hf n)
  have hFp : ∀ n, PeriodicInterior 0 (F n) := by
    intro n p hp i
    have hne : (3 : Fin 4) ≠ Fin.castSucc i := (Fin.castSucc_lt_last i).ne'
    show (p 3 + (Pi.single (Fin.castSucc i) (2 * a 0) : Point) 3) • f n _ = p 3 • f n p
    rw [Pi.single_eq_of_ne hne, add_zero, hfp n p hp i]
  have hFbox : ∀ n, ∀ p ∈ Q0box 0, F n p = yField (q n) p := fun n p hp => by
    show p 3 • f n p = p 3 • _
    rw [hfe n hp]
  have hcs : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ p ∈ Slab, ‖F m p - F n p‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := cauchy_Nf hq ε hε
    refine ⟨N, fun m hm n hn => hB (F m - F n) ε ((hFc m).sub (hFc n)) ?_ ?_⟩
    · intro p hp i; simp only [Pi.sub_apply]; rw [hFp m p hp i, hFp n p hp i]
    · intro p hp
      simp only [Pi.sub_apply]; rw [hFbox m p hp, hFbox n p hp, ← Pi.sub_apply, ← yField_sub]
      exact (norm_yField_le _ hp).trans (hN m hm n hn).le
  obtain ⟨Flim, hFlim⟩ : ∃ Flim : Point → St, ∀ p, Flim p = tailLimSt (fun n => F n p) := ⟨_, fun _ => rfl⟩
  have hlim : ∀ p ∈ Slab, Tendsto (fun n => F n p) atTop (𝓝 (Flim p)) := by
    intro p hp
    have hc : CauchySeq fun n => F n p := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := hcs (ε / 2) (half_pos hε)
      exact ⟨N, fun m hm n hn => by
        rw [dist_eq_norm]; exact (hN m hm n hn p hp).trans_lt (half_lt_self hε)⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    have : Flim p = x := (hFlim p).trans (tailLimSt_eq hx)
    rw [this]; exact hx
  have hU : TendstoUniformlyOn F Flim atTop Slab := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hcs (ε / 2) (half_pos hε)
    refine eventually_atTop.2 ⟨N, fun n hn p hp => ?_⟩
    have ht : Tendsto (fun m => ‖F n p - F m p‖) atTop (𝓝 ‖F n p - Flim p‖) :=
      ((hlim p hp).const_sub _).norm
    have hle : ‖F n p - Flim p‖ ≤ ε / 2 :=
      le_of_tendsto ht (eventually_atTop.2 ⟨N, fun m hm => hN n hn m hm p hp⟩)
    rw [dist_comm, dist_eq_norm]
    exact hle.trans_lt (half_lt_self hε)
  have hFlc : ContinuousOn Flim Slab := hU.continuousOn (Eventually.of_forall hFc)
  refine ⟨fun p => (p 3)⁻¹ • Flim p,
    ((continuous_apply 3).continuousOn.inv₀ (fun p hp => ne_of_gt hp.1)).smul hFlc, ?_, ?_⟩
  · intro p hp i
    have hne : (3 : Fin 4) ≠ Fin.castSucc i := (Fin.castSucc_lt_last i).ne'
    have hper : Flim (fun j => p j + (Pi.single (Fin.castSucc i) (2 * a 0) : Point) j) = Flim p := by
      rw [hFlim, hFlim]
      congr 1; funext n; exact hFp n p hp i
    show (p 3 + (Pi.single (Fin.castSucc i) (2 * a 0) : Point) 3)⁻¹ •
      Flim (fun j => p j + (Pi.single (Fin.castSucc i) (2 * a 0) : Point) j) = (p 3)⁻¹ • Flim p
    rw [Pi.single_eq_of_ne hne, add_zero, hper]
  · intro p hp
    have hg : Flim p = gLim q p := by
      rw [hFlim]; show tailLimSt _ = tailLimSt _
      congr 1; funext n; exact hFbox n p hp
    show (p 3)⁻¹ • Flim p = _
    rw [hg, TVq_clsLim hq hp]

/-- The explicit limit element, conditional only on the quotient-free `BoxToSlab`. -/
def qlimB (hB : BoxToSlab) {q : ℕ → Fprime} (hq : CauchySeq q) : Fprime := qlim hq (perGap_of_boxToSlab hB hq)

/-- PRIMARY modulo `BoxToSlab`. -/
theorem primary_of_boxToSlab (hB : BoxToSlab) {q : ℕ → Fprime} (hq : CauchySeq q) :
    TendstoUniformlyOn (fun n => yField (q n)) (yField (qlimB hB hq)) atTop (Q0box 0) :=
  primary_conditional hq _

end KWFprimeLimit261
