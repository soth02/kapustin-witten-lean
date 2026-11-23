import Input3PhysicalWeakPDE
import Input3SmoothTestLocalization

open MeasureTheory Set Filter Input3SmoothPeriodicTests Input3PeriodicCubeFTC
open GmOffDiagSym159 Input3ModeJump Input3PhysicalKernel CubeOrthogonality1160
open scoped ContDiff BigOperators Interval Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3SmoothPhysical

theorem entry_integrable (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (f : Space → ℂ) (hf : Continuous f)
    (z : Space) (k l : Fin 24) : IntegrableOn (fun r => f r * sourceEntry i y s z k l r) (Q 3) := by
  simp_rw [sourceEntry_eq i hy hy4 hs hs4 hne]
  have hc := hf.mul ((slice_regular i hy hy4 hs hs4 hne k l).1.comp (continuous_id.sub (continuous_const : Continuous (fun _ : Space => z))))
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc))).mono_set (Q_subset 3)

theorem sourceRead_congr (i : Fin 5) (F G : Family) (y s : ℝ) (z : Space)
    (h : ∀ r, G (y,r) = F (y,r)) (k l : Fin 24) :
    sourceRead i G y s z k l = sourceRead i F y s z k l := by simp only [sourceRead,h]

theorem local_green {lo a s b hi : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b)
    (hb : b < 4) (hla : lo < a) (hbh : b < hi)
    (F : Family) (hF : ContDiffOn ℝ ∞ F (Ioo lo hi ×ˢ (univ : Set Space)))
    (hP : ∀ y ∈ Ioo lo hi, Periodic (fun r => F (y,r)))
    (hFa : ∀ r, F (a,r) = 0) (hFb : ∀ r, F (b,r) = 0) (z : Space) :
    (∀ k l, IntervalIntegrable (fun y => sourceRead 0 (heightDerivative F) y s z k l) volume a b ∧
      (∀ j, IntervalIntegrable (fun y => sourceRead 0 (jointPD j F) y s z k l) volume a b) ∧
      IntervalIntegrable (fun y => ((y⁻¹ : ℝ) : ℂ) * sourceRead 0 F y s z k l) volume a b) ∧
    weakOperator F z a s b = F (s,z) • (1 : M24) ∧
    ∀ v : KWFmu370.St, cR (KWXprimeU0.M 3) *ᵥ
      (weakOperator F z a s b *ᵥ complexFlat (MWLitCpackElaboration1201.Cpack1201 v)) = F (s,z) • complexFlat v := by
  have hab := (has.trans hsb).le
  obtain ⟨G,hG,hGP,he⟩ := localize F hla hab hbh hF hP
  have hd {y : ℝ} (hy : y ∈ Icc a b) (r : Space) : fderiv ℝ G (y,r) = fderiv ℝ F (y,r) := by
    have hE : G =ᶠ[𝓝 (y,r)] F := by
      filter_upwards [continuous_fst.continuousAt (he y hy)] with p hp using hp p.2
    exact hE.fderiv_eq
  have hc (A B : Family) (h : ∀ y ∈ Icc a b, ∀ r, A (y,r) = B (y,r)) (k l : Fin 24) :
      (fun y => sourceRead 0 A y s z k l) =ᵐ[volume.restrict (Ι a b)] (fun y => sourceRead 0 B y s z k l) := by
    rw [uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact sourceRead_congr 0 B A y s z (h y ⟨hy.1.le,hy.2⟩) k l
  have HH := hc (heightDerivative G) (heightDerivative F) (fun y hy r => congrArg (fun L : (ℝ × Space) →L[ℝ] ℂ => L (1,0)) (hd hy r))
  have HT (j : Fin 3) := hc (jointPD j G) (jointPD j F)
    (fun y hy r => congrArg (fun L : (ℝ × Space) →L[ℝ] ℂ => L (0,Pi.single j 1)) (hd hy r))
  have HV (k l : Fin 24) := (Filter.EventuallyEq.rfl (f := fun y : ℝ => ((y⁻¹ : ℝ):ℂ))).mul
    (hc G F (fun y hy => (he y hy).self_of_nhds) k l)
  have IG : weakOperator G z a s b = weakOperator F z a s b := by
    have eH : sourceIntegral (heightDerivative G) z a s b = sourceIntegral (heightDerivative F) z a s b := by
      ext k l; exact intervalIntegral.integral_congr_ae_restrict (HH k l)
    have eT (j : Fin 3) : sourceIntegral (jointPD j G) z a s b = sourceIntegral (jointPD j F) z a s b := by
      ext k l; exact intervalIntegral.integral_congr_ae_restrict (HT j k l)
    have eV : sourcePotential G z a s b = sourcePotential F z a s b := by
      ext k l; exact intervalIntegral.integral_congr_ae_restrict (HV k l)
    simp only [weakOperator,eH,eT,eV]
  have hGa (r : Space) := ((he a ⟨le_rfl,hab⟩).self_of_nhds r).trans (hFa r)
  have hGb (r : Space) := ((he b ⟨hab,le_rfl⟩).self_of_nhds r).trans (hFb r)
  have hs := (he s ⟨has.le,hsb.le⟩).self_of_nhds z
  refine ⟨fun k l => ?_,?_,fun v => ?_⟩
  · obtain ⟨h,t,v⟩ := physical_integrability ha has hsb hb G hG hGP hGa hGb z k l
    exact ⟨h.congr (HH k l),fun j => (t j).congr (HT j k l),v.congr (HV k l)⟩
  · simpa only [IG,hs] using physical_green ha has hsb hb G hG hGP hGa hGb z
  · simpa only [IG,hs] using physical_packed_green ha has hsb hb G hG hGP hGa hGb z v

end Input3SmoothPhysical
