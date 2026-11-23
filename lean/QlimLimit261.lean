import FoldLimit261
/-! Job fprime-limit-261-524fc8: conditional assembly of `qlim : Fprime`. The single open input is the frozen GAP
statement `PerGap` (torus descent: the raw limit class has a continuous period-6 representative on `Slab`).
Everything else (FPred, the chart theorem and the uniform limit) is proved from it. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace KWFprimeLimit261
open Filter Topology KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 KWFprime255 KWFprime257

/-- FROZEN GAP (first unsupported step): the torus descent of `f = g / y`. -/
def PerGap {q : ℕ → Fprime} (hq : CauchySeq q) : Prop := HasPeriodicRep 0 0 (clsLim hq)

theorem rho_congr {C : ℝ} {F G : Point → St} (h : Set.EqOn F G (Q0box 0)) (hF : RhoBound C F) : RhoBound C G :=
  ⟨fun p hp => h hp ▸ hF.1 p hp, fun p hp p' hp' hd => by rw [← h hp, ← h hp']; exact hF.2 p hp p' hp' hd⟩

theorem clsLim_FPred {q : ℕ → Fprime} (hq : CauchySeq q) (hper : PerGap hq) :
    FPred (⟨clsLim hq, hper⟩ : Fper540 0 0) := by
  obtain ⟨f, hf, hfp, hfe⟩ := hper
  obtain ⟨M, hM, hMb⟩ := cauchy_bound hq
  refine ⟨f, hf, hfp, hfe, M, hM, rho_congr (fun p hp => ?_) (rho_gLim hq hMb)⟩
  change gLim q p = p 3 • f p
  rw [hfe hp, yField_clsLim hq hp]

/-- The explicit limit element (conditional on the frozen GAP `PerGap`). -/
def qlim {q : ℕ → Fprime} (hq : CauchySeq q) (hper : PerGap hq) : Fprime :=
  ⟨⟨clsLim hq, hper⟩, clsLim_FPred hq hper⟩

theorem yField_qlim {q : ℕ → Fprime} (hq : CauchySeq q) (hper : PerGap hq) :
    Set.EqOn (gLim q) (yField (qlim hq hper)) (Q0box 0) := fun p hp =>
  (yField_clsLim hq hp).symm

/-- PRIMARY (conditional on `PerGap`): the normalized fields of `q n` converge uniformly on `Q0box 0` to the
normalized field `p ↦ p 3 • TVq 0 St (1/3) 0 (qlim).val.val p` of the explicit `qlim`. -/
theorem primary_conditional {q : ℕ → Fprime} (hq : CauchySeq q) (hper : PerGap hq) :
    TendstoUniformlyOn (fun n => yField (q n)) (yField (qlim hq hper)) atTop (Q0box 0) :=
  (tendstoUniformlyOn_gLim hq).congr_right (yField_qlim hq hper)

end KWFprimeLimit261
