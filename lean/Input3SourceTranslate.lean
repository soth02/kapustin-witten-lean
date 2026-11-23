import Input3SmoothPhysical
import Input3CubeIntegration

open MeasureTheory Set CubeOrthogonality1160 Input3PeriodicCubeFTC Input3SmoothPeriodicTests
open KWTargetPerturbation Input3PhysicalKernel GmOffDiagSym159 Input3SeparatedKernel
open scoped ContDiff BigOperators Interval
set_option autoImplicit false
noncomputable section
namespace Input3SmoothPhysical

noncomputable def sourceEntry (i : Fin 5) (y s : ℝ) (z : Space) (k l : Fin 24) (r : Space) : ℂ :=
  ((KWXprimeU0.flat (physical i (pt r y) (pt z s) (KWXprimeU0.flat.symm (Pi.single l 1))) k : ℝ) : ℂ)

theorem sourceEntry_eq (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (z : Space) (k l : Fin 24) (r : Space) :
    sourceEntry i y s z k l r = kernel i y s (r - z) k l := by
  have hg : Guard (pt r y) (pt z s) :=
    ⟨(pt_slab _ _).2 ⟨hy,hy4⟩, (pt_slab _ _).2 ⟨hs,hs4⟩,
     (guard_iff _ _).2 (Or.inr (by simpa only [pt_height] using hne))⟩
  have hdisp : disp (pt r y) (pt z s) = r-z := by ext j; simp [disp,pt,Fin.snoc_castSucc]
  unfold sourceEntry
  rw [physical_entry _ _ _ hg, pt_height, pt_height, hdisp]
  rfl

theorem slice_regular (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) :
    Continuous (fun r => kernel i y s r k l) ∧ Periodic (fun r => kernel i y s r k l) := by
  let b := fun n : Input3SeparatedKernel.Lattice => Input3SeparatedKernel.coeff i y s n k l
  let term := fun n : Input3SeparatedKernel.Lattice => fun r : Space => ((1/216 : ℂ) * b n) * phase 3 n r
  have he (r : Space) : HasSum (fun n => term n r) (kernel i y s r k l) := by
    simpa only [term,b,mul_assoc,phase_eq,mul_comm (Input3SeparatedKernel.coeff i y s _ k l)] using
      entry_series i hy hy4 hs hs4 hne k l r
  have hsumb := summable_coeff i hy hy4 hs hs4 hne k l
  constructor
  · have hct : Continuous (fun r : Space => ∑' n, term n r) := by
      apply continuous_tsum (u := fun n => ‖(1/216 : ℂ)‖ * ‖b n‖)
      · exact fun n => continuous_const.mul (continuous_phase 3 n)
      · exact hsumb.mul_left _
      · intro n r
        simp [term,norm_mul,Input3SmoothPeriodicTests.phase_norm]
    exact hct.congr (fun r => (he r).tsum_eq)
  · intro r j
    change kernel i y s (r + Pi.single j 6) k l = kernel i y s r k l
    rw [← (he (r + Pi.single j 6)).tsum_eq, ← (he r).tsum_eq]
    exact tsum_congr (fun n => by simp only [term,period_phase n r j])

noncomputable def translate (F : Family) (z : Space) (p : ℝ × Space) := F (p.1,p.2+z)

theorem translate_smooth (F : Family) (hF : ContDiff ℝ ∞ F) (z : Space) : ContDiff ℝ ∞ (translate F z) :=
  hF.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))

theorem translate_periodic (F : Family) (hP : ∀ y, Periodic (fun r => F (y,r))) (z : Space) :
    ∀ y, Periodic (fun r => translate F z (y,r)) := by
  intro y r j
  simpa [translate,add_right_comm] using hP y (r+z) j

theorem translate_derivative (F : Family) (hF : ContDiff ℝ ∞ F) (z : Space) :
    heightDerivative (translate F z) = translate (heightDerivative F) z := by
  funext p
  have h := (hasDerivAt_height (translate F z) (translate_smooth F hF z) p.1 p.2).deriv
  exact h.symm.trans (hasDerivAt_height F hF p.1 (p.2+z)).deriv

def sourceRead (i : Fin 5) (F : Family) (y s : ℝ) (z : Space) (k l : Fin 24) : ℂ :=
  ∫ r in Q 3, F (y,r) * sourceEntry i y s z k l r

theorem shift_read (i : Fin 5) (F : Family) (hF : Continuous F)
    (hP : ∀ y, Periodic (fun r => F (y,r))) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (z : Space) (k l : Fin 24) :
    read i (translate F z) y s k l = sourceRead i F y s z k l := by
  have hK := slice_regular i hy hy4 hs hs4 hne k l
  let f := fun r : Space => F (y,r) * kernel i y s (r-z) k l
  have hf : Continuous f := (hF.comp (continuous_const.prodMk continuous_id)).mul
    (hK.1.comp (continuous_id.sub continuous_const))
  have hp : Periodic f := by
    intro r j
    dsimp only [f]
    have hp1 : F (y,r+Pi.single j 6) = F (y,r) := hP y r j
    have hp2 : kernel i y s ((r-z)+Pi.single j 6) k l = kernel i y s (r-z) k l := hK.2 (r-z) j
    rw [hp1, show r + Pi.single j 6 - z = (r-z) + Pi.single j 6 by abel, hp2]
  have H := Input3CubeTorus.cube_translate f hf hp z
  unfold read sourceRead
  simp_rw [readout_eq i hy hy4 hs hs4 hne, sourceEntry_eq i hy hy4 hs hs4 hne]
  simpa only [f,translate,add_sub_cancel_right] using H

theorem shift_read_ae (i : Fin 5) (F : Family) (hF : Continuous F)
    (hP : ∀ y, Periodic (fun r => F (y,r))) {a s b : ℝ}
    (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4) (z : Space) (k l : Fin 24) :
    (fun y => read i (translate F z) y s k l) =ᵐ[volume.restrict (Ι a b)]
      (fun y => sourceRead i F y s z k l) := by
  apply (ae_restrict_iff' measurableSet_uIoc).2
  have hn : ∀ᵐ y : ℝ ∂volume, y ≠ s := by simp [ae_iff]
  filter_upwards [hn] with y hne hy
  rw [uIoc_of_le (has.trans hsb).le] at hy
  exact shift_read i F hF hP (ha.trans hy.1) (hy.2.trans_lt hb) (ha.trans has) (hsb.trans hb) hne z k l

end Input3SmoothPhysical
