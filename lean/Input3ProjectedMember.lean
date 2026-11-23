import Input3ProjectedLift
import Input3MomentDerivative
import Input3MomentLimits
import SeamProbe802

open KWTargetPerturbation KWXprimeU1 Set
open KWFmu370 (St)
open Input3FiniteChart (Space)
open MWLitSpModeContract784 (xi modeLiftFactor)
set_option autoImplicit false
noncomputable section
namespace Input3OriginalProjectors

theorem moment_smooth (n : Label) (x : Space) (U : Point → St) (hc : ContDiffOn ℝ 1 U KWMW272.Slab)
    {C : ℝ} (hd : KWFprime255.RhoBound C (RhoD U 3)) :
    ContDiffOn ℝ 1 (moment n x U) band := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    (isOpen_Ioo.uniqueDiffOn (𝕜 := ℝ))).mpr
  refine ⟨by simp,fun s => (ContinuousLinearMap.smulRightL ℝ ℝ St 1) (s⁻¹ • moment n x (RhoD U 3) s),?_,?_⟩
  · rw [contDiffOn_zero]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ St 1).continuous.comp_continuousOn
      ((continuousOn_id.inv₀ (fun s hs => hs.1.ne')).smul (moment_cont n x _ (rho_cont U hc 3) hd.1))
  · intro s hs
    exact (moment_derivative n x U hc hd hs).hasFDerivAt.hasFDerivWithinAt

noncomputable def candidate (n : Label) (t : Space) (U : Point → St) :=
  lift n (moment n 0 U) (moment n t U)

theorem candidate_bounds (n : Label) (t : Space) (U : Point → St) (hc : ContDiffOn ℝ 1 U KWMW272.Slab)
    {C : ℝ} (hC : 0≤C) (hU : KWFprime255.RhoBound C U) (hD : KWFprime255.RhoBound C (RhoD U 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ KWFprime255.RhoBound B (candidate n t U) ∧
      ∀ i : Fin 4, KWFprime255.RhoBound B (RhoD (candidate n t U) i) := by
  let A := 2*C
  have hA : 0≤A := by dsimp [A]; positivity
  let f := moment n 0 U
  let g := moment n t U
  let df := moment n 0 (RhoD U 3)
  let dg := moment n t (RhoD U 3)
  have hf : ProfileBound A f := moment_bound n 0 U hc.continuousOn hC hU
  have hg : ProfileBound A g := moment_bound n t U hc.continuousOn hC hU
  have hdf : ProfileBound A df := moment_bound n 0 _ (rho_cont U hc 3) hC hD
  have hdg : ProfileBound A dg := moment_bound n t _ (rho_cont U hc 3) hC hD
  have jets (p : Point) (hp : p ∈ Q) := weighted_jets n f g df dg (Q_sub_slab hp)
    (moment_derivative n 0 U hc hD hp.2) (moment_derivative n t U hc hD hp.2)
  have hv : KWFprime255.RhoBound (modeLiftFactor n*A) (candidate n t U) := lift_bound n hA hf hg
  have hN : KWFprime255.RhoBound (modeLiftFactor n*A) (RhoD (candidate n t U) 3) :=
    RhoBound_congr (fun p hp => (jets p hp).1.symm) (lift_bound n hA hdf hdg)
  have hslots (i : Fin 4) : ∃ B : ℝ, KWFprime255.RhoBound B (RhoD (candidate n t U) i) := by
    refine Fin.lastCases ⟨_,hN⟩ (fun j => ?_) i
    let D := 8*|xi n j| * A
    have hD0 : 0≤D := by dsimp [D]; positivity
    refine ⟨modeLiftFactor n*D,RhoBound_congr (fun p hp => ((jets p hp).2 j).symm)
      (lift_bound n hD0 (scale_profile (xi n j) hA hg) ?_)⟩
    simpa only [abs_neg] using scale_profile (-(xi n j)) hA hf
  choose b hb using hslots
  let B := |modeLiftFactor n*A| + ∑ i, |b i|
  have hb0 : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg (fun i _ => abs_nonneg (b i))
  refine ⟨B,add_nonneg (abs_nonneg _) hb0,MWLitSpModeXprime802Probe.rhoBound_mono
    ((le_abs_self _).trans (le_add_of_nonneg_right hb0)) hv,fun i => ?_⟩
  apply MWLitSpModeXprime802Probe.rhoBound_mono _ (hb i)
  exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (b j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem candidate_member (n : Label) (t : Space) (U : Point → St)
    (hc : ContDiffOn ℝ 1 U KWMW272.Slab) {C : ℝ} (hC : 0≤C) (hU : KWFprime255.RhoBound C U)
    (hD : KWFprime255.RhoBound C (RhoD U 3)) (ht : TraceBC U) :
    ∃ v : KWHmu396.HmuSub 0 0, EqOn (KWMW268.T268 0 v) (candidate n t U) Q ∧ XPred (KWHmu396.mkH 0 0 v) :=
  KWX4Consumer368.candidate_for_X5 _ (lift_smooth n (moment_smooth n 0 U hc hD) (moment_smooth n t U hc hD))
    (lift_periodic n _ _) (lift_trace n (moment_trace n 0 U hc.continuousOn hU.1 ht)
      (moment_trace n t U hc.continuousOn hU.1 ht)) (candidate_bounds n t U hc hC hU hD)

end Input3OriginalProjectors
