import Input3CompressedPhysicalField
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriodSeparation (Space Label profile coefficient chartCoefficient)
open Input3SourceModes (coord)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3LocalGreen

theorem compress_integrable {k : ℕ} {F : Point→St} (hc : ContinuousOn F Slab)
    (hz : ∀ p∈Slab, 2≤p 3 → F p=0) (hi : IntegrableOn F (Q0box k)) :
    IntegrableOn (fun p => mag k • compress k F p) (Q0box 0) := by
  classical
  let W := (Q0box k).indicator F
  have hW : Integrable W volume := (integrable_indicator_iff (KWMW268Seam.Q0box_open k).measurableSet).mpr hi
  have hs := (integrable_comp_smul_iff volume W (mag_pos k).ne').mpr hW
  have hcomp : IntegrableOn (compress k F) (Q0box 0) := by
    have hm := (KWMW268Seam.Q0box_open 0).measurableSet
    apply hs.norm.integrableOn.mono' (((compress_cont hc hz).mono (fun _ hp => hp.2)).aestronglyMeasurable hm)
    filter_upwards [ae_restrict_mem hm] with p hp
    change ‖compress k F p‖≤‖W (mag k • p)‖
    by_cases h : mag k*p 3<3
    · rw [show W (mag k • p)=F (mag k • p) from Set.indicator_of_mem (mag_cell hp (by linarith)) _]
      rw [show compress k F p=F (mag k • p) from if_pos h]
    · change ‖trim F (mag k • p)‖≤_
      rw [show trim F (mag k • p)=0 from if_neg h,norm_zero]
      exact norm_nonneg _
  exact hcomp.smul (mag k)

theorem scale_pt (k : ℕ) (x : Space) (s : ℝ) :
    mag k • pt x (s/mag k)=pt (mag k • x) s := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change mag k*(s/mag k)=s
    field_simp [(mag_pos k).ne']
  · simp only [Pi.smul_apply,pt,Fin.snoc_castSucc]

theorem compressed_mode (k : ℕ) (U : Point→St) {s : ℝ} (hs : s<3) (n : Label) :
    profile 0 (compress k U) (s/mag k) n=profile k U s n := by
  funext l
  let f := fun x : Space => coord l (U (pt x s))
  have ep (x : Space) : compress k U (pt x (s/mag k))= U (pt (mag k • x) s) := by
    rw [compress,scale_pt];exact if_pos hs
  simp only [profile,chartCoefficient,ep]
  have eq := Input3AllPeriodSeparation.coefficient_scaled (a_pos k) f (-n)
  convert eq using 1
  unfold coefficient Input3SmoothPeriodicTests.coefficient
  norm_num [a,mag,f]

theorem compressed_good {k : ℕ} {U : Point→St} {s : ℕ→ℝ} (hs : ∀ j,s j∈Ioo 0 1)
    (hz : Tendsto s atTop (𝓝[>] 0))
    (hf : ∀ n : Label, Tendsto (fun j => ((s j:ℝ):ℂ) • profile k U (s j) n) atTop (𝓝 0)) :
    (∀ j,0<s j/mag k) ∧ Tendsto (fun j => s j/mag k) atTop (𝓝[>] 0) ∧
      ∀ n : Label, Tendsto (fun j => (((s j/mag k:ℝ)):ℂ) • profile 0 (compress k U) (s j/mag k) n) atTop (𝓝 0) := by
  have hp (j : ℕ) := div_pos (hs j).1 (mag_pos k)
  have h0 : Tendsto (fun j => s j/mag k) atTop (𝓝 0) := by
    simpa only [zero_div] using (hz.mono_right nhdsWithin_le_nhds).div_const (mag k)
  refine ⟨hp,tendsto_nhdsWithin_iff.mpr ⟨h0,Eventually.of_forall hp⟩,?_⟩
  intro n
  have H := (hf n).const_smul ((mag k : ℂ)⁻¹)
  have eq (j : ℕ) := compressed_mode k U (s:=s j) (by linarith [(hs j).2]) n
  simp_rw [eq,Complex.ofReal_div]
  simpa only [div_eq_inv_mul,smul_smul,smul_zero] using H

end Input3LocalGreen
