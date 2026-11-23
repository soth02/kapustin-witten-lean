import CPhysOriginalFourierJointInterior093

set_option autoImplicit false
namespace CPhysOriginalRadialJointContinuity113
theorem original_radialDeriv_joint_continuousOn
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    ContinuousOn (fun th : ℝ × ℝ => KWCPhys363.radialDeriv v n th.1 th.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let E : ℝ × ℝ → KWCPhys363.C24 :=
    fun th => KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
  have hs : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have he : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E S :=
    CPhysOriginalFourierJointInterior093.original_profile_joint_interior_contDiffOn v hv n
  have hcf : ContinuousOn (fderiv ℝ E) S :=
    he.continuousOn_fderiv_of_isOpen hs (by simp)
  have hid (th : ℝ × ℝ) (hth : th ∈ S) :
      KWCPhys363.radialDeriv v n th.1 th.2 = fderiv ℝ E th (1, 0) := by
    have hd : HasFDerivAt E (fderiv ℝ E th) th :=
      (he.differentiableOn (by simp)).hasFDerivAt (hs.mem_nhds hth)
    have hc : HasDerivAt (fun u : ℝ => (u, th.2)) (1, 0) th.1 :=
      (hasDerivAt_id th.1).prodMk (hasDerivAt_const th.1 th.2)
    have hsection : HasDerivAt (fun u : ℝ => E (u, th.2))
        (fderiv ℝ E th (1, 0)) th.1 :=
      HasFDerivAt.comp_hasDerivAt (l := E) th.1 hd hc
    ext k
    exact (hasDerivAt_pi.mp hsection k).deriv
  exact (hcf.clm_apply continuousOn_const).congr hid
end CPhysOriginalRadialJointContinuity113
