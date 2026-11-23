import CPhysOriginalFourierMixedDerivatives099
import CPhysOutputTnPrincipalSplit115
set_option autoImplicit false
open scoped Topology ContDiff
open Filter
namespace CPhysOriginalOutputRadialCommutation168

/-- Coordinate derivative of a fixed matrix action along a curve with coordinate derivatives. -/
theorem mv_hasDerivAt (B : KWCPhys363.Mat24) (w : ℝ → KWCPhys363.C24)
    (w' : KWCPhys363.C24) (t : ℝ)
    (hw : ∀ j, HasDerivAt (fun u : ℝ => w u j) (w' j) t) (i : Fin 24) :
    HasDerivAt (fun u : ℝ => KWCPhys363.mv B (w u) i) (KWCPhys363.mv B w' i) t := by
  unfold KWCPhys363.mv
  exact HasDerivAt.sum fun j _ => (hw j).const_mul _

/-- The literal `Tn` at a fixed height is a fixed linear expression in the height derivative
and the value at that height, so coordinate derivatives of those pass through `Tn`. -/
theorem Tn_hasDerivAt_of_slices (n : ℤ) (g : ℝ → KWCPhys363.P) (g' : KWCPhys363.P)
    (h t : ℝ)
    (hE : ∀ j, HasDerivAt (fun u : ℝ => KWCPhys363.extend (g u) h j)
      (KWCPhys363.extend g' h j) t)
    (hD : ∀ j, HasDerivAt (fun u : ℝ => KWCPhys363.heightDeriv (g u) h j)
      (KWCPhys363.heightDeriv g' h j) t) (k : Fin 24) :
    HasDerivAt (fun u : ℝ => KWCPhys363.Tn n (g u) h k)
      (KWCPhys363.Tn n g' h k) t := by
  have hAng : ∀ j, HasDerivAt (fun u : ℝ => KWCPhys363.angular n (g u) h j)
      (KWCPhys363.angular n g' h j) t := fun j =>
    ((hE j).const_mul _).add (mv_hasDerivAt _ _ _ t hE j)
  have hL : ∀ j, HasDerivAt
      (fun u : ℝ => (KWCPhys363.angular n (g u) h +
        (KWCPhys363.a h : ℂ) • KWCPhys363.mv KWCPhys363.L (KWCPhys363.extend (g u) h)) j)
      ((KWCPhys363.angular n g' h +
        (KWCPhys363.a h : ℂ) • KWCPhys363.mv KWCPhys363.L (KWCPhys363.extend g' h)) j) t :=
    fun j => (hAng j).add ((mv_hasDerivAt _ _ _ t hE j).const_mul _)
  have hIn : ∀ j, HasDerivAt
      (fun u : ℝ => (KWCPhys363.mv (KWCPhys363.A h) (KWCPhys363.heightDeriv (g u) h) +
        KWCPhys363.mv (KWCPhys363.C h) (KWCPhys363.angular n (g u) h +
          (KWCPhys363.a h : ℂ) • KWCPhys363.mv KWCPhys363.L (KWCPhys363.extend (g u) h)) +
        KWCPhys363.mv (KWCPhys363.V0 h) (KWCPhys363.extend (g u) h)) j)
      ((KWCPhys363.mv (KWCPhys363.A h) (KWCPhys363.heightDeriv g' h) +
        KWCPhys363.mv (KWCPhys363.C h) (KWCPhys363.angular n g' h +
          (KWCPhys363.a h : ℂ) • KWCPhys363.mv KWCPhys363.L (KWCPhys363.extend g' h)) +
        KWCPhys363.mv (KWCPhys363.V0 h) (KWCPhys363.extend g' h)) j) t :=
    fun j => ((mv_hasDerivAt _ _ _ t hD j).add (mv_hasDerivAt _ _ _ t hL j)).add
      (mv_hasDerivAt _ _ _ t hE j)
  exact mv_hasDerivAt _ _ _ t hIn k

/-- On the open product chart, a `C²` function has an attained radial derivative
along every strict-height slice. -/
theorem radial_slice_differentiableAt (F : ℝ × ℝ → ℂ)
    (hF : ContDiffOn ℝ 2 F ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1))
    (t h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun u : ℝ => F (u, h)) t := by
  have ho : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    isOpen_univ.prod isOpen_Ioo
  have hd : DifferentiableAt ℝ F (t, h) :=
    (hF.contDiffAt (ho.mem_nhds ⟨Set.mem_univ t, hh⟩)).differentiableAt (by norm_num)
  have hc : HasDerivAt (fun u : ℝ => (u, h)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t h)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt t hc
  exact h2.differentiableAt

/-- Height slice derivative as a Fréchet-derivative evaluation (at a differentiability point). -/
theorem height_slice_deriv_eq (F : ℝ × ℝ → ℂ) (u h : ℝ)
    (hF : DifferentiableAt ℝ F (u, h)) :
    deriv (fun x : ℝ => F (u, x)) h = fderiv ℝ F (u, h) (0, 1) := by
  have hc : HasDerivAt (fun x : ℝ => (u, x)) (0, 1) h :=
    (hasDerivAt_const h u).prodMk (hasDerivAt_id h)
  exact (hF.hasFDerivAt.comp_hasDerivAt h hc).deriv

/-- On the open product chart, the height derivative of a `C²` function has an attained
radial derivative at every strict height. -/
theorem height_slice_deriv_differentiableAt (F : ℝ × ℝ → ℂ)
    (hF : ContDiffOn ℝ 2 F ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1))
    (t h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun u : ℝ => deriv (fun x : ℝ => F (u, x)) h) t := by
  have ho : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    isOpen_univ.prod isOpen_Ioo
  have hat (u : ℝ) : ContDiffAt ℝ 2 F (u, h) :=
    hF.contDiffAt (ho.mem_nhds ⟨Set.mem_univ u, hh⟩)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (t, h) :=
    ((hat t).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hct : HasDerivAt (fun u : ℝ => (u, h)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t h)
  have hdt : HasDerivAt (fun u : ℝ => fderiv ℝ F (u, h))
      (fderiv ℝ (fderiv ℝ F) (t, h) (1, 0)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t hct
  have h3 : HasDerivAt (fun u : ℝ => fderiv ℝ F (u, h) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (t, h) (1, 0) (0, 1) + fderiv ℝ F (t, h) 0) t :=
    hdt.clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))
  have eqt : (fun u : ℝ => deriv (fun x : ℝ => F (u, x)) h) =ᶠ[𝓝 t]
      (fun u : ℝ => fderiv ℝ F (u, h) (0, 1)) :=
    Filter.Eventually.of_forall fun u =>
      height_slice_deriv_eq F u h ((hat u).differentiableAt (by norm_num))
  exact h3.differentiableAt.congr_of_eventuallyEq eqt

/-- The coordinate chart function of the original profile is `C²` on the open product chart
(from the accepted joint interior smoothness theorem). -/
theorem original_coord_contDiffOn_two (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (j : Fin 24) :
    ContDiffOn ℝ 2
      (fun th : ℝ × ℝ => KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2 j)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
  contDiffOn_pi.mp ((contDiffOn_infty.mp
    (CPhysOriginalFourierJointInterior093.original_profile_joint_interior_contDiffOn
      v hv n)) 2) j

/-- Attained radial derivative of the value slice at a strict height. -/
theorem extend_prof_hasDerivAt (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t h : ℝ)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (j : Fin 24) :
    HasDerivAt (fun u : ℝ => KWCPhys363.extend (KWCPhys363.prof v n u) h j)
      (KWCPhys363.radialDeriv v n t h j) t :=
  (radial_slice_differentiableAt _ (original_coord_contDiffOn_two v hv n j) t h hh).hasDerivAt

/-- Attained radial derivative of the height-derivative slice at a strict height. -/
theorem heightDeriv_prof_differentiableAt (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t h : ℝ)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) (j : Fin 24) :
    DifferentiableAt ℝ
      (fun u : ℝ => KWCPhys363.heightDeriv (KWCPhys363.prof v n u) h j) t :=
  height_slice_deriv_differentiableAt _ (original_coord_contDiffOn_two v hv n j) t h hh

theorem original_Tn_hasDerivAt_radial
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) (t h : ℝ)
    (hh0 : 0 < h) (hh1 : h < 1) (k : Fin 24) :
    HasDerivAt
      (fun u : ℝ => KWCPhys363.Tn n (KWCPhys363.prof v n u) h k)
      (KWCPhys363.Tn n
        (fun H : KWCPhys363.Height => KWCPhys363.radialDeriv v n t (H : ℝ)) h k) t := by
  have hh : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨hh0, hh1⟩
  set g' : KWCPhys363.P :=
    fun H : KWCPhys363.Height => KWCPhys363.radialDeriv v n t (H : ℝ) with hg'
  -- near a strict height, the extension of the radial profile is the radial slice
  have hext : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 →
      KWCPhys363.extend g' x = KWCPhys363.radialDeriv v n t x := by
    intro x hx
    have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    simp only [KWCPhys363.extend, hx', dite_true, hg']
  apply Tn_hasDerivAt_of_slices
  · intro j
    rw [hext h hh]
    exact extend_prof_hasDerivAt v hv n t h hh j
  · intro j
    have hev : (fun x : ℝ => KWCPhys363.extend g' x j) =ᶠ[𝓝 h]
        (fun x : ℝ => KWCPhys363.radialDeriv v n t x j) := by
      filter_upwards [isOpen_Ioo.mem_nhds hh] with x hx
      rw [hext x hx]
    have hval : KWCPhys363.heightDeriv g' h j =
        deriv (fun u : ℝ => KWCPhys363.heightDeriv (KWCPhys363.prof v n u) h j) t := by
      rw [CPhysOriginalFourierMixedDerivatives099.original_height_radial_mixed_commute
        v hv n t h hh j]
      exact hev.deriv_eq
    rw [hval]
    exact (heightDeriv_prof_differentiableAt v hv n t h hh j).hasDerivAt

end CPhysOriginalOutputRadialCommutation168
