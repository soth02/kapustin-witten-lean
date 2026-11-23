import MWLitSpModeContract784
import Consumer368
/-! Job mwlit-m5bxprime-802-45b29c, rule-16 API probe (not a proof of M5b).
Kernel-checks only the glue from the four `candidate_for_X5` inputs at
`U := embedModeProfile n w` to the literal conclusion of 784:188-193.
The four inputs are proved in writing (PROOF.md), not here. -/
noncomputable section
namespace MWLitSpModeXprime802Probe
open Set MWLitSpModeContract784

theorem xprime_of_embed_facts (n : Fin 3 → ℤ) (w : ℝ → ModeState)
    (hreg : ContDiffOn ℝ 1 (embedModeProfile n w) KWMW272.Slab)
    (hper : KWGraph545.PeriodicInterior 0 (embedModeProfile n w))
    (htrace : KWXprimeU1.TraceBC (embedModeProfile n w))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ KWFprime255.RhoBound C (embedModeProfile n w) ∧
      ∀ i : Fin 4, KWFprime255.RhoBound C (KWXprimeU1.RhoD (embedModeProfile n w) i)) :
    ∃ u : KWXprimeU1.Xprime,
      EqOn (KWHmu396.Tq 0 0 u.val) (embedModeProfile n w) (KWMW268.Q0box 0) := by
  obtain ⟨v, hv, hx⟩ := KWX4Consumer368.candidate_for_X5 (embedModeProfile n w) hreg hper htrace hb
  exact ⟨(⟨KWHmu396.mkH 0 0 v, hx⟩ : {q : KWHmu396.HmuQ 0 0 // KWXprimeU1.XPred q}),
    fun p hp => by rw [KWHmu396.Tq_mk]; exact hv hp⟩

/-- RhoBound is monotone in its constant (used to merge the five rows into one C). -/
theorem rhoBound_mono {C D : ℝ} (hCD : C ≤ D) {f : KWTargetPerturbation.Point → KWFmu370.St}
    (h : KWFprime255.RhoBound C f) : KWFprime255.RhoBound D f :=
  ⟨fun p hp => (h.1 p hp).trans hCD, fun p hp q hq hd =>
    (h.2 p hp q hq hd).trans (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (div_nonneg dist_nonneg
      (le_of_lt hp.2.1)) _))⟩

/-- The Xprime projector through the flattening is the cast PiCoord matrix (XprimeU0:352-353). -/
theorem piPlus_flat_symm (z : Fin 24 → ℝ) :
    KWXprimeU0.PiPlus (KWXprimeU0.flat.symm z) =
      KWXprimeU0.flat.symm (Matrix.toLin' (cast24 KWXprimeU0.PiCoord) z) := by
  simp [KWXprimeU0.PiPlus, cast24]

#print axioms xprime_of_embed_facts
#print axioms rhoBound_mono
#print axioms piPlus_flat_symm

end MWLitSpModeXprime802Probe
