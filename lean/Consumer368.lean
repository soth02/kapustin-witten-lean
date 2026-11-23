import Membership368
noncomputable section
set_option autoImplicit false
namespace KWX4Consumer368
open Set KWTargetPerturbation KWFmu370

theorem candidate_for_X5 (U : Point → St)
    (hreg : ContDiffOn ℝ 1 U KWMW272.Slab)
    (hper : KWGraph545.PeriodicInterior 0 U)
    (htrace : KWXprimeU1.TraceBC U)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ KWFprime255.RhoBound C U ∧
      ∀ i : Fin 4, KWFprime255.RhoBound C (KWXprimeU1.RhoD U i)) :
    ∃ v : KWHmu396.HmuSub 0 0,
      EqOn (KWMW268.T268 0 v) U (KWMW268.Q0box 0) ∧
      KWXprimeU1.XPred (KWHmu396.mkH 0 0 v) :=
  KWX4Membership365.reconstruct U hreg hper htrace hb

end KWX4Consumer368
