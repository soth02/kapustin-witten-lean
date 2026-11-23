import MWLitLprimePhysicalLinearMap772

set_option autoImplicit false
noncomputable section

namespace Input3ForcingField
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545

/-- L1 (772:257-266 generic): the old weight of the raw state equals `ratio y • (y • f)` on the open cell. -/
theorem wt_raw_eq (f : Point → KWFmu370.St) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    KWFmu370.wt 0 0 (KWX4Membership365.raw f) p =
      KWX4Membership365.ratio (p 3) • (p 3 • f p) := by
  have hy : p 3 ≠ 0 := ne_of_gt hp.2.1
  have hT : KWMW268.TV 0 KWFmu370.St (KWX4Membership365.raw f) p = f p :=
    KWX4Membership365.T_raw f hp
  unfold KWFmu370.wt KWX4Membership365.ratio
  change rS (p 3) ^ (-((0 : ℝ) - 1)) • KWMW268.TV 0 KWFmu370.St (KWX4Membership365.raw f) p =
    (rS (p 3) / p 3) • (p 3 • f p)
  rw [zero_sub, neg_neg, Real.rpow_one, hT, smul_smul, div_mul_cancel₀ _ hy]

/-- L2 (772:270-278 generic): y-weighted `RhoBound` gives the old `rS`-weighted `C0Bound` of `raw f`. -/
theorem raw_c0bound (f : Point → KWFmu370.St) {C : ℝ} (hC : 0 ≤ C)
    (hRho : KWFprime255.RhoBound C (fun p => p 3 • f p)) :
    ∃ D : ℝ, 0 ≤ D ∧
      KWMW268.C0Bound 0 (1 / 3) D (KWFmu370.wt 0 0 (KWX4Membership365.raw f)) := by
  obtain ⟨L, hL, hlip⟩ := KWX4Membership365.ratio_lipschitz
  refine ⟨C * (1 + 4 * L), mul_nonneg hC (by linarith), ?_⟩
  exact KWFmu370.C0Bound_congr (fun p hp => (wt_raw_eq f hp).symm)
    (KWX4Membership365.ratio_multiplier hC hL hlip hRho)

/-- L3 (772:282-284 generic): `raw f ∈ FmuSub 0 St (1/3) 0` from `hb` alone. -/
theorem raw_fmuSub_mem (f : Point → KWFmu370.St)
    (hb : ∃ C, 0 ≤ C ∧ KWFprime255.RhoBound C (fun p => p 3 • f p)) :
    KWX4Membership365.raw f ∈ KWFmu370.FmuSub 0 KWFmu370.St (1 / 3) 0 := by
  obtain ⟨C, hC, h⟩ := hb
  exact raw_c0bound f hC h

/-- The quotient class of the raw representative (772:287-288 generic). -/
noncomputable def fmuQOfField (f : Point → KWFmu370.St)
    (hb : ∃ C, 0 ≤ C ∧ KWFprime255.RhoBound C (fun p => p 3 • f p)) :
    KWFmu387.FmuQ 0 KWFmu370.St (1 / 3) 0 :=
  KWFmu387.mkQ' 0 KWFmu370.St (1 / 3) 0 ⟨KWX4Membership365.raw f, raw_fmuSub_mem f hb⟩

/-- L4 (772:290-294 generic). -/
theorem fmuQOfField_chart (f : Point → KWFmu370.St)
    (hb : ∃ C, 0 ≤ C ∧ KWFprime255.RhoBound C (fun p => p 3 • f p))
    {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (fmuQOfField f hb) p = f p := by
  unfold fmuQOfField
  rw [KWFmu387.TVq_mk]
  exact KWX4Membership365.T_raw f hp

/-- L5: the `Fper540 0 0` element, `HasPeriodicRep` witnessed by `f` itself. -/
noncomputable def fperOfField (f : Point → KWFmu370.St) (hc : ContinuousOn f KWMW272.Slab)
    (hper : KWGraph545.PeriodicInterior 0 f)
    (hb : ∃ C, 0 ≤ C ∧ KWFprime255.RhoBound C (fun p => p 3 • f p)) :
    KWGraph545.Fper540 0 0 :=
  ⟨fmuQOfField f hb, ⟨f, hc, hper, fun _ hp => (fmuQOfField_chart f hb hp).symm⟩⟩

/-- L6 / 775 I1: the generic Fprime constructor; `FPred` witnessed by `f` itself. -/
noncomputable def fprimeOfField (f : Point → KWFmu370.St) (hc : ContinuousOn f KWMW272.Slab)
    (hper : KWGraph545.PeriodicInterior 0 f)
    (hb : ∃ C, 0 ≤ C ∧ KWFprime255.RhoBound C (fun p => p 3 • f p)) :
    KWFprime255.Fprime :=
  ⟨fperOfField f hc hper hb, ⟨f, hc, hper, fun _ hp => (fmuQOfField_chart f hb hp).symm, hb⟩⟩

variable (f : Point → KWFmu370.St) (hc : ContinuousOn f KWMW272.Slab)
  (hper : KWGraph545.PeriodicInterior 0 f)
  (hb : ∃ C, 0 ≤ C ∧ KWFprime255.RhoBound C (fun p => p 3 • f p))

/-- (a) chart identity. -/
theorem fprimeOfField_chart :
    Set.EqOn (KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (fprimeOfField f hc hper hb).val.val) f
      (KWMW268.Q0box 0) :=
  fun _ hp => fmuQOfField_chart f hb hp


end Input3ForcingField
