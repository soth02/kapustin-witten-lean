import Input3ExteriorPhysical
import Input3SourceCollars
import Input3PhysicalActionSplit
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3SourceModes Input3HolderRadial
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3ExteriorSource

def collars (p : Point) := {q : Point | 2*q 3≤p 3 ∨ 2*p 3≤q 3}
theorem collar_measurable (p : Point) : MeasurableSet (collars p) :=
  (measurableSet_le (measurable_const.mul (measurable_pi_apply _)) measurable_const).union
    (measurableSet_le measurable_const (measurable_pi_apply _))

theorem weight_bound {y s : ℝ} (hy : 0<y) (hs : 0<s) :
    s⁻¹*(min y s/max y s) ≤ y⁻¹ := by
  rcases le_total s y with h|h
  · rw [min_eq_right h,max_eq_left h]; field_simp
  · rw [min_eq_left h,max_eq_right h]
    have ht := (div_le_one hs).2 h
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hs.le) ht).trans (inv_anti₀ hy h)

theorem integrable (i : Fin 5) (p : Point) (hp : p∈KWMW272.Slab) :
    IntegrableOn (fun q => ‖physical i p q‖) (collars p) sourceMeasure := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarPhysical.bound
  let y := p 3
  have hy : 0<y := hp.1
  apply Input3SourceCollars.weighted_of_bound _ (Input3ExteriorPhysical.measurable i p).norm (collar_measurable p) (C*y⁻¹*(y⁻¹)^3)
  filter_upwards [ae_restrict_mem ((collar_measurable p).inter Input3SourceBand.cell_meas)] with q hq
  have hs : 0<q 3 := hq.2.2.1
  have hs4 : q 3<4 := hq.2.2.2
  have ht := weight_bound hy hs
  have h := H i p q hp ⟨hs,hs4⟩ hq.1
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)).trans
  have hu := inv_anti₀ hy (le_max_left y (q 3))
  have h3 := pow_le_pow_left₀ (inv_nonneg.mpr (hy.trans_le (le_max_left _ _)).le) hu 3
  have h4 := mul_le_mul ht h3 (pow_nonneg (inv_nonneg.mpr (hy.trans_le (le_max_left _ _)).le) _) (inv_nonneg.mpr hy.le)
  change _ ≤ C*y⁻¹*(y⁻¹)^3
  nlinarith only [mul_le_mul_of_nonneg_left h4 hC.le]

private theorem majorant (C : ℝ) {y : ℝ} (hy : 0<y) :
    let g := fun s : ℝ => (Ioc 0 y).indicator (fun _ => C/y) s +
      (Ioi y).indicator (fun s => C*y*s^(-(2:ℝ))) s
    Integrable g ∧ (∫ s, g s)=2*C := by
  intro g
  have ha : IntegrableOn (fun _ : ℝ => C/y) (Ioc 0 y) := integrableOn_const.2 (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  have hb : IntegrableOn (fun s : ℝ => C*y*s^(-(2:ℝ))) (Ioi y) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ)< -1) hy).const_mul (C*y)
  have h1 := ha.integrable_indicator measurableSet_Ioc
  have h2 := hb.integrable_indicator measurableSet_Ioi
  refine ⟨h1.add h2,?_⟩
  change (∫ s : ℝ, _+_) = _
  rw [integral_add h1 h2,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    setIntegral_const,Real.volume_real_Ioc_of_le hy.le,sub_zero,smul_eq_mul,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hy]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp
  ring

/-- Uniform absolute original 920 far moment on the full half-open torus cell and both noncomparable height collars. -/
theorem far_moment :
    ∃ B : ℝ, 0<B ∧ ∀ (ζ : ℝ → ℝ), (∀ u : ℝ, 1/32≤u → ζ u=0) → ∀ i : Fin 5, ∀ p : Point,
      p∈KWMW272.Slab →
      IntegrableOn (fun q => ‖Input3Shell.far ζ i p q‖) (collars p) sourceMeasure ∧
      (∫ q in collars p, ‖Input3Shell.far ζ i p q‖ ∂sourceMeasure) ≤ B := by
  obtain ⟨C,hC,H⟩ := Input3ExteriorPhysical.whole_cube
  refine ⟨2*C,by positivity,?_⟩
  intro ζ hζ i p hp
  let y := p 3
  have hy : 0<y := hp.1
  let A := collars p
  have hA := collar_measurable p
  have he (q : Point) (hq : q∈A) : Input3Shell.far ζ i p q=physical i p q :=
    Input3UniformFarCore.far_eq ζ hζ p q hp.1 hq i
  have hi := integrable i p hp
  constructor
  · exact hi.congr_fun (fun q hq => (congrArg norm (he q hq)).symm) hA
  rw [setIntegral_congr_fun hA (fun q hq => congrArg norm (he q hq))]
  let f := A.indicator (fun q => ‖physical i p q‖)
  have hfi : Integrable f sourceMeasure := hi.integrable_indicator hA
  have hCint : Integrable (fun q => (f q:ℂ)) sourceMeasure := hfi.ofReal
  have hF := source_fubini _ hCint
  let F := fun s : ℝ => s⁻¹*(∫ r in Dcell, f (pt r s))
  have hFF : (fun s : ℝ => ((s⁻¹:ℝ):ℂ)*(∫ r in Dcell, (f (pt r s):ℂ)))=fun s => (F s:ℂ) := by
    funext s
    rw [integral_complex_ofReal,←Complex.ofReal_mul]
  change IntegrableOn _ _ _ ∧ _ = _ at hF
  rw [hFF,integral_complex_ofReal,integral_complex_ofReal] at hF
  have hI : IntegrableOn F (Ioo 0 4) := by simpa only [Complex.ofReal_re] using hF.1.re
  rw [←integral_indicator hA]
  change (∫ q, f q ∂sourceMeasure)≤_
  rw [Complex.ofReal_injective hF.2]
  let G := fun s : ℝ => (Ioc 0 y).indicator (fun _ => C/y) s+
    (Ioi y).indicator (fun s => C*y*s^(-(2:ℝ))) s
  obtain ⟨hG,hGval⟩ := majorant C hy
  have hG0 (s : ℝ) : 0≤G s := by
    apply add_nonneg
    · apply indicator_nonneg; intro _ _; positivity
    · apply indicator_nonneg; intro q hq
      have hq0 : 0<q := hy.trans hq
      positivity
  refine (setIntegral_mono_on hI hG.integrableOn measurableSet_Ioo ?_).trans
    ((integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hG0) hG).trans_eq hGval)
  intro s hs
  have hfe (r : Space) : f (pt r s) = if 2*s≤y ∨ 2*y≤s then ‖physical i p (pt r s)‖ else 0 := by
    classical
    simp only [f,A,collars,indicator_apply,mem_setOf_eq,pt_height,y]
  by_cases hor : 2*s≤y ∨ 2*y≤s
  · have h := H i p hp s hs.1 hs.2 hor
    change (∫ r in Dcell, _) ≤ C*(min y s/max y s) at h
    have hfpt : F s=s⁻¹*(∫ r in Dcell, ‖physical i p (pt r s)‖) := by simp only [F,hfe,if_pos hor]
    rw [hfpt]
    apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.1.le)).trans
    rcases hor with hc|hc
    · have hl : s<y := by linarith [hs.1]
      simp only [G,indicator_of_mem (show s∈Ioc 0 y from ⟨hs.1,hl.le⟩),
        indicator_of_not_mem (show s∉Ioi y from not_lt.mpr hl.le),add_zero,min_eq_right hl.le,max_eq_left hl.le]
      apply le_of_eq
      field_simp [hs.1.ne',hy.ne']
    · have hh : y<s := by linarith
      simp only [G,indicator_of_not_mem (show s∉Ioc 0 y from fun h => (not_le.mpr hh) h.2),
        indicator_of_mem (show s∈Ioi y from hh),zero_add,min_eq_left hh.le,max_eq_right hh.le,
        Real.rpow_neg hs.1.le,Real.rpow_two]
      apply le_of_eq
      field_simp [hs.1.ne',hy.ne']; ring
  · have hh : F s=0 := by simp only [F,hfe,if_neg hor,integral_zero,mul_zero]
    rw [hh]
    exact hG0 s

end Input3ExteriorSource
