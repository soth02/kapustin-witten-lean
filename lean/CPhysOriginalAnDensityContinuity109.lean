import CPhysOriginalFourierJointInterior093

set_option autoImplicit false
open scoped ContDiff BigOperators
namespace CPhysOriginalAnDensityContinuity109

theorem original_anDensity_joint_continuousOn_interior
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    ContinuousOn
      (fun th : ℝ × ℝ =>
        KWCPhys363.AnDensity n (KWCPhys363.prof v n th.1) th.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let E : ℝ × ℝ → KWCPhys363.C24 := fun th =>
    KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
  have hS : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hE : ContDiffOn ℝ (∞ : WithTop ℕ∞) E S :=
    CPhysOriginalFourierJointInterior093.original_profile_joint_interior_contDiffOn v hv n
  have hEc : ContinuousOn E S := hE.continuousOn
  have hF : ContinuousOn (fderiv ℝ E) S :=
    hE.continuousOn_fderiv_of_isOpen hS (by simp)
  have hD : ContinuousOn (fun th =>
      KWCPhys363.heightDeriv (KWCPhys363.prof v n th.1) th.2) S := by
    have hDc := hF.clm_apply
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => ((0, 1) : ℝ × ℝ)) S)
    apply hDc.congr
    intro th hth
    have hd : DifferentiableAt ℝ E th :=
      (hE.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hth)
    have hcurve : HasDerivAt (fun x : ℝ => (th.1, x)) (0, 1) th.2 :=
      (hasDerivAt_const th.2 th.1).prodMk (hasDerivAt_id th.2)
    have hs := hd.hasFDerivAt.comp_hasDerivAt th.2 hcurve
    ext k
    exact (hasDerivAt_pi.mp hs k).deriv
  have hA : ContinuousOn (fun th =>
      KWCPhys363.angular n (KWCPhys363.prof v n th.1) th.2) S := by
    apply continuousOn_pi.mpr
    intro k
    have hc : ContinuousOn (fun th => E th k) S := (continuous_apply k).comp_continuousOn hEc
    have hm : ContinuousOn (fun th => KWCPhys363.mv KWCPhys363.G (E th) k) S := by
      unfold KWCPhys363.mv
      apply continuousOn_finset_sum
      intro i hi
      exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn hEc)
    exact (continuousOn_const.mul hc).add hm
  have hsqE : ContinuousOn (fun th => KWCPhys363.square (E th)) S := by
    unfold KWCPhys363.square
    apply continuousOn_finset_sum
    intro k hk
    exact ((continuous_apply k).comp_continuousOn hEc).norm.pow 2
  have hsqD : ContinuousOn (fun th =>
      KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n th.1) th.2)) S := by
    unfold KWCPhys363.square
    apply continuousOn_finset_sum
    intro k hk
    exact ((continuous_apply k).comp_continuousOn hD).norm.pow 2
  have hsqA : ContinuousOn (fun th =>
      KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n th.1) th.2)) S := by
    unfold KWCPhys363.square
    apply continuousOn_finset_sum
    intro k hk
    exact ((continuous_apply k).comp_continuousOn hA).norm.pow 2
  have hp : ContinuousOn (fun th : ℝ × ℝ => KWCPhys363.p th.2) S :=
    continuousOn_const.sub (continuous_snd.continuousOn.pow 2)
  have hpne : ∀ th ∈ S, KWCPhys363.p th.2 ≠ 0 := by
    intro th hth
    have hh : 0 < th.2 ∧ th.2 < 1 := hth.2
    have hsq : th.2 ^ 2 < 1 := by nlinarith [sq_nonneg (th.2 - 1)]
    exact ne_of_gt (sub_pos.mpr hsq)
  have hhne : ∀ th ∈ S, th.2 ^ 2 ≠ 0 := by
    intro th hth
    exact pow_ne_zero 2 (ne_of_gt hth.2.1)
  exact ((hsqE.div_const 4).add (hp.mul hsqD)).add (hsqA.div hp hpne) |>.add
    (hsqE.div (continuous_snd.continuousOn.pow 2) hhne)

end CPhysOriginalAnDensityContinuity109
