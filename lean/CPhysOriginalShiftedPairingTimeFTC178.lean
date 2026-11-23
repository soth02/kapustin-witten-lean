import CPhysOriginalOutputRadialCommutation168
import CPhysOriginalFourierSupport079
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.Support
set_option autoImplicit false
open scoped BigOperators ContDiff Topology
open Filter
namespace CPhysOriginalShiftedPairingTimeFTC178
open KWCPhys363
open CPhysOriginalOutputRadialCommutation168

/-- C1 fixed-height value and height-derivative curves from the supplied C2 chart. -/
theorem chart_slices_contDiff_one (F : ℝ × ℝ → ℂ)
    (hF : ContDiffOn ℝ 2 F ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1))
    (h : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiff ℝ 1 (fun t : ℝ => F (t,h)) ∧
      ContDiff ℝ 1 (fun t : ℝ => deriv (fun x : ℝ => F (t,x)) h) := by
  have ho : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    isOpen_univ.prod isOpen_Ioo
  have hat (t : ℝ) : ContDiffAt ℝ 2 F (t,h) :=
    hF.contDiffAt (ho.mem_nhds ⟨Set.mem_univ t, hh⟩)
  have hc : ContDiff ℝ 1 (fun t : ℝ => (t,h)) :=
    contDiff_id.prodMk contDiff_const
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((hat t).of_le (by norm_num)).comp t hc.contDiffAt
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    have hd : ContDiffAt ℝ 1 (fderiv ℝ F) (t,h) :=
      (hat t).fderiv_right (m := 1) (by norm_num)
    have he : ContDiffAt ℝ 1 (fun u : ℝ => fderiv ℝ F (u,h) (0,1)) t :=
      (hd.comp t hc.contDiffAt).clm_apply contDiffAt_const
    apply he.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun u =>
      height_slice_deriv_eq F u h ((hat u).differentiableAt (by norm_num))

theorem mv_contDiff_one (B : Mat24) (w : ℝ → C24)
    (hw : ∀ j, ContDiff ℝ 1 (fun t => w t j)) (i : Fin 24) :
    ContDiff ℝ 1 (fun t => mv B (w t) i) := by
  unfold mv
  exact ContDiff.sum fun j _ => (contDiff_const (c := (B i j : ℂ))).mul (hw j)

theorem Tn_contDiff_one (n : ℤ) (g : ℝ → P) (h : ℝ)
    (hE : ∀ j, ContDiff ℝ 1 (fun t => extend (g t) h j))
    (hD : ∀ j, ContDiff ℝ 1 (fun t => heightDeriv (g t) h j)) (k : Fin 24) :
    ContDiff ℝ 1 (fun t => Tn n (g t) h k) := by
  have hAng : ∀ j, ContDiff ℝ 1 (fun t => angular n (g t) h j) := fun j =>
    ((contDiff_const (c := Complex.I * (n : ℂ))).mul (hE j)).add (mv_contDiff_one _ _ hE j)
  have hL : ∀ j, ContDiff ℝ 1
      (fun t => (angular n (g t) h + (a h : ℂ) • mv L (extend (g t) h)) j) :=
    fun j => (hAng j).add ((contDiff_const (c := (a h : ℂ))).mul (mv_contDiff_one _ _ hE j))
  have hIn : ∀ j, ContDiff ℝ 1
      (fun t => (mv (A h) (heightDeriv (g t) h) +
        mv (C h) (angular n (g t) h + (a h : ℂ) • mv L (extend (g t) h)) +
        mv (V0 h) (extend (g t) h)) j) :=
    fun j => ((mv_contDiff_one _ _ hD j).add (mv_contDiff_one _ _ hL j)).add
      (mv_contDiff_one _ _ hE j)
  exact mv_contDiff_one _ _ hIn k

/-- Attained differentiation of the literal conjugate-first shifted pairing. -/
theorem original_shifted_pairing_hasDerivAt
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (t : ℝ) :
    HasDerivAt
      (fun u => (∑ i : Fin 24, star (extend (prof v n u) h i) *
        (Tn n (prof v n u) h - (1 / 2 : ℂ) • extend (prof v n u) h) i).re)
      ((∑ i : Fin 24, (star (radialDeriv v n t h i) *
        (Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h) i +
        star (extend (prof v n t) h i) *
        (Tn n (fun H : Height => radialDeriv v n t (H : ℝ)) h -
          (1 / 2 : ℂ) • radialDeriv v n t h) i)).re) t := by
  have hw (i : Fin 24) := extend_prof_hasDerivAt v hv n t h ⟨hh0,hh1⟩ i
  have hz (i : Fin 24) :=
    (original_Tn_hasDerivAt_radial v hv n t h hh0 hh1 i).sub ((hw i).const_mul (1/2 : ℂ))
  have hp := HasDerivAt.sum (u := Finset.univ) fun i _ =>
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hw i)).mul (hz i)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hp

theorem original_shifted_pairing_contDiff_one
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    ContDiff ℝ 1
      (fun t => (∑ i : Fin 24, star (extend (prof v n t) h i) *
        (Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h) i).re) := by
  have hs (i : Fin 24) := chart_slices_contDiff_one _
    (original_coord_contDiffOn_two v hv n i) h ⟨hh0,hh1⟩
  have hw (i : Fin 24) := (hs i).1
  have hd (i : Fin 24) : ContDiff ℝ 1
      (fun t => heightDeriv (prof v n t) h i) := (hs i).2
  have hz (i : Fin 24) := (Tn_contDiff_one n (fun t => prof v n t) h hw hd i).sub
    ((contDiff_const (c := (1/2 : ℂ))).mul (hw i))
  exact Complex.reCLM.contDiff.comp (ContDiff.sum (s := Finset.univ) fun i _ =>
    (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hw i)).mul (hz i))

theorem original_shifted_pairing_hasCompactSupport
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    HasCompactSupport
      (fun t => (∑ i : Fin 24, star (extend (prof v n t) h i) *
        (Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h) i).re) := by
  obtain ⟨lo,hi,eps,_,_,hs⟩ :=
    CPhysOriginalFourierSupport079.original_profile_common_support v hv
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro t ht
  by_contra hm
  have hout : t < lo ∨ hi < t := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hm
  have hh : h ∈ Set.Ioc (0 : ℝ) 1 := ⟨hh0,hh1.le⟩
  have hz : extend (prof v n t) h = 0 := by
    simp only [extend, hh, dite_true]
    exact hs n t ⟨h,hh⟩ (hout.elim (fun ht => Or.inl ht) (fun ht => Or.inr (Or.inl ht)))
  exact ht (by simp [hz])

theorem original_shifted_pairing_time_FTC
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let g : ℝ → P := fun t => prof v n t;
    let d : ℝ → P := fun t (H : Height) => radialDeriv v n t (H : ℝ);
    let w : ℝ → C24 := fun t => extend (g t) h;
    let dw : ℝ → C24 := fun t => radialDeriv v n t h;
    let z : ℝ → C24 := fun t => Tn n (g t) h - (1 / 2 : ℂ) • w t;
    let dz : ℝ → C24 := fun t => Tn n (d t) h - (1 / 2 : ℂ) • dw t;
    let J : ℝ → ℝ := fun t => (∑ i : Fin 24, star (w t i) * z t i).re;
    let F : ℝ → ℝ := fun t =>
      (∑ i : Fin 24, (star (dw t i) * z t i + star (w t i) * dz t i)).re;
    (∀ t : ℝ, HasDerivAt J (F t) t) ∧
      MeasureTheory.Integrable F MeasureTheory.volume ∧
      (∫ t : ℝ, F t ∂MeasureTheory.volume) = 0 := by
  dsimp only
  let J : ℝ → ℝ := fun t => (∑ i : Fin 24, star (extend (prof v n t) h i) *
    (Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h) i).re
  let F : ℝ → ℝ := fun t => (∑ i : Fin 24, (star (radialDeriv v n t h i) *
    (Tn n (prof v n t) h - (1 / 2 : ℂ) • extend (prof v n t) h) i +
    star (extend (prof v n t) h i) *
    (Tn n (fun H : Height => radialDeriv v n t (H : ℝ)) h -
      (1 / 2 : ℂ) • radialDeriv v n t h) i)).re
  have hder : ∀ t, HasDerivAt J (F t) t :=
    original_shifted_pairing_hasDerivAt v hv n h hh0 hh1
  have hc : ContDiff ℝ 1 J := original_shifted_pairing_contDiff_one v hv n h hh0 hh1
  have hs : HasCompactSupport J := original_shifted_pairing_hasCompactSupport v hv n h hh0 hh1
  have he : deriv J = F := funext fun t => (hder t).deriv
  have hi : MeasureTheory.Integrable F MeasureTheory.volume := by
    rw [← he]
    exact (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  refine ⟨hder, hi, ?_⟩
  exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hder hi
    (hc.continuous.integrable_of_hasCompactSupport hs)
end CPhysOriginalShiftedPairingTimeFTC178
