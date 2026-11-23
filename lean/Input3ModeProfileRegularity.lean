import Input3OriginalModeCommutation
import Input3PairedPacking

open KWTargetPerturbation KWXprimeU1 Set Filter
open Input3OriginalProjectors
open KWFmu370 (St)
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound embedModeProfile xi modeLiftFactor)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

noncomputable def row (i : Fin 2) : ModeState →L[ℝ] St :=
  KWXprimeU0.flat.symm.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)

theorem norm_row_le (i : Fin 2) (u : ModeState) : ‖row i u‖ ≤ ‖u‖ := by
  rw [← KWXprimeU0.norm_flat]
  change ‖KWXprimeU0.flat (KWXprimeU0.flat.symm _)‖ ≤ _
  simpa only [LinearEquiv.apply_symm_apply] using norm_le_pi_norm u i

theorem row_bound (i : Fin 2) {C : ℝ} {w : ℝ → ModeState} (h : ModeProfileRhoBound C w) :
    ProfileBound C (fun s => row i (w s)) := by
  refine ⟨fun s hs => (norm_row_le i _).trans (h.1 s hs),fun s hs r hr hsr => ?_⟩
  rw [← map_sub]
  exact (norm_row_le i _).trans (h.2 s hs r hr hsr)

theorem embed_lift (n : Label) (w : ℝ → ModeState) :
    embedModeProfile n w = lift n (fun y => row 0 (w y)) (fun y => row 1 (w y)) := by
  funext p
  unfold embedModeProfile lift
  rw [map_add,map_smul,map_smul]
  rfl

theorem profile_cont {w : ℝ → ModeState} {C : ℝ} (h : ModeProfileRhoBound C w) :
    ContinuousOn w band := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hfrac : Continuous (fun z : ℝ => |y-z|/y) := (continuous_const.sub continuous_id).abs.div_const y
  have hh : Continuous (fun z : ℝ => C * (|y-z|/y)^(1/3:ℝ)) :=
    continuous_const.mul (hfrac.rpow_const (fun _ => Or.inr (by norm_num)))
  have hz : C*(|y-y|/y)^(1/3:ℝ)=0 := by simp
  have he : ∀ᶠ z in 𝓝 y, C*(|y-z|/y)^(1/3:ℝ) < ε :=
    hh.continuousAt.eventually_lt continuousAt_const (hz ▸ hε)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.1 he
  refine ⟨min d (y/2),lt_min hd (half_pos hy.1),fun z hzb hdist => ?_⟩
  have hd1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [Real.dist_eq,abs_sub_comm] at hd2
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (h.2 y hy z hzb hd2.le) (hball hd1)

theorem profile_smooth {w : ℝ → ModeState} {C : ℝ}
    (hd : ∀ s ∈ band, DifferentiableAt ℝ w s)
    (hB : ModeProfileRhoBound C (fun s => s • deriv w s)) : ContDiffOn ℝ 1 w band := by
  have h : ContinuousOn (deriv w) band := by
    apply ContinuousOn.congr ((continuousOn_id.inv₀ (fun s (hs : s ∈ band) => hs.1.ne')).smul (profile_cont hB))
    exact fun s hs => (inv_smul_smul₀ hs.1.ne' _).symm
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0)
    (isOpen_Ioo.uniqueDiffOn (𝕜 := ℝ))).mpr
  refine ⟨by simp,fun s => (ContinuousLinearMap.smulRightL ℝ ℝ ModeState 1) (deriv w s),?_,?_⟩
  · rw [contDiffOn_zero]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ModeState 1).continuous.comp_continuousOn h
  · exact fun s hs => (hd s hs).hasDerivAt.hasFDerivAt.hasFDerivWithinAt

theorem reduced_bound (n : Label) {f g df dg : ℝ → St} {C : ℝ} (hC : 0≤C)
    (hf : ProfileBound C f) (hg : ProfileBound C g)
    (hdf : ProfileBound C df) (hdg : ProfileBound C dg)
    (hfd : ∀ s ∈ band, HasDerivAt f (s⁻¹ • df s) s)
    (hgd : ∀ s ∈ band, HasDerivAt g (s⁻¹ • dg s) s) :
    ∃ B : ℝ, 0≤B ∧ KWFprime255.RhoBound B (lift n f g) ∧
      ∀ i : Fin 4, KWFprime255.RhoBound B (RhoD (lift n f g) i) := by
  have jets (p : Point) (hp : p ∈ Q) := weighted_jets n f g df dg (Q_sub_slab hp)
    (hfd _ hp.2) (hgd _ hp.2)
  have hv := lift_bound n hC hf hg
  have hN : KWFprime255.RhoBound (modeLiftFactor n*C) (RhoD (lift n f g) 3) :=
    RhoBound_congr (fun p hp => (jets p hp).1.symm) (lift_bound n hC hdf hdg)
  have hslots (i : Fin 4) : ∃ B : ℝ, KWFprime255.RhoBound B (RhoD (lift n f g) i) := by
    refine Fin.lastCases ⟨_,hN⟩ (fun j => ?_) i
    let D := 8*|xi n j| * C
    have hD0 : 0≤D := by dsimp [D]; positivity
    refine ⟨modeLiftFactor n*D,RhoBound_congr (fun p hp => ((jets p hp).2 j).symm)
      (lift_bound n hD0 (scale_profile (xi n j) hC hg) ?_)⟩
    simpa only [abs_neg] using scale_profile (-(xi n j)) hC hf
  choose b hb using hslots
  let B := |modeLiftFactor n*C| + ∑ i, |b i|
  have hb0 : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg (fun i _ => abs_nonneg (b i))
  refine ⟨B,add_nonneg (abs_nonneg _) hb0,MWLitSpModeXprime802Probe.rhoBound_mono
    ((le_abs_self _).trans (le_add_of_nonneg_right hb0)) hv,fun i => ?_⟩
  apply MWLitSpModeXprime802Probe.rhoBound_mono _ (hb i)
  exact (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (abs_nonneg _)))

end Input3ModeSurjectivity
