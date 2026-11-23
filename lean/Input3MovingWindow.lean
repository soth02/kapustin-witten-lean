import Input3MovingOperators
import Input3MovingHeights
import Input3EntireFarMoment
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial CubeOrthogonality1160
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3MovingWindow

noncomputable def band (p : Point) (w : ℝ) : Set Point := {q | |p 3-q 3|≤w}
theorem measurable_band (p : Point) (w : ℝ) : MeasurableSet (band p w) :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_const.sub (measurable_pi_apply 3))) measurable_const

theorem slice_cont {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) {p : Point} (hp : p∈KWMW272.Slab) {s : ℝ} (hs : 0<s) (hs4 : s<4) (hn : p 3≠s) :
    Continuous (fun r => far ζ i p (pt r s)) := by
  have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
  exact (continuous_const.sub (hζ.1.continuous.comp (((Input3FarCutoff.continuous_radius p).comp hpt).div_const _))).smul
    (Input3MovingOperators.slice_physical_cont i hp hs hs4 hn)

theorem slice {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab → ∀ s : ℝ, 0<s → s<4 →
    p 3≠s → (∫ r in Dcell, ‖far ζ i p (pt r s)‖)≤C*(p 3)^(-(1/3):ℝ)*min (p 3) s*|p 3-s|^(-(2/3):ℝ) := by
  obtain ⟨A,hA,H⟩ := Input3MovingOperators.values
  refine ⟨(128:ℝ)^(1/3:ℝ)*A,by positivity,?_⟩
  intro i p hp s hs hs4 hn
  let K := (128:ℝ)^(1/3:ℝ)*(p 3)^(-(1/3):ℝ)
  have hK : 0≤K := by dsimp only [K];have := hp.1;positivity
  have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
  have hc := (((Input3FarCutoff.continuous_radius p).comp hpt).rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ)≤1/3))).mul
    (Input3MovingOperators.slice_physical_cont i hp hs hs4 hn).norm
  have hi : IntegrableOn (fun r => (rT p (pt r s))^(1/3:ℝ)*‖physical i p (pt r s)‖) Dcell := by
    unfold IntegrableOn;rw [←cube_eq_Dcell];exact integrableOn_Q_of_continuous 3 hc
  have hj : IntegrableOn (fun r => ‖far ζ i p (pt r s)‖) Dcell := by
    unfold IntegrableOn;rw [←cube_eq_Dcell];exact integrableOn_Q_of_continuous 3 (slice_cont hζ i hp hs hs4 hn).norm
  apply (integral_mono hj (hi.const_mul K) (fun r => ?_)).trans
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (H i p hp s hs hs4 hn) hK).trans_eq (by dsimp only [K];ring)
  · let q := pt r s
    have hr : 0≤rT p q := Real.sqrt_nonneg _
    have hh := Input3FarCutoff.mask hζ hp.1 hr (show rT p q≤2*rT p q by linarith)
    change ‖(1-ζ (rT p q/p 3)) • physical i p q‖≤K*((rT p q)^(1/3:ℝ)*‖physical i p q‖)
    apply (norm_smul_le (1-ζ (rT p q/p 3)) (physical i p q)).trans
    rw [Real.norm_eq_abs,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem mass {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab → ∀ w : ℝ, 0<w →
    (∫ q in band p w, ‖far ζ i p q‖ ∂sourceMeasure)≤C*(w/p 3)^(1/3:ℝ) := by
  obtain ⟨A,hA,H⟩ := slice hζ
  refine ⟨6*A,by positivity,?_⟩
  intro i p hp w hw
  let y := p 3
  have hy : 0<y := hp.1
  let G := A*y^(-(1/3):ℝ)
  have hG : 0≤G := by dsimp only [G];positivity
  let f := (band p w).indicator (fun q => ‖far ζ i p q‖)
  have hf : Measurable f := ((measurable_const.sub (hζ.1.continuous.measurable.comp ((Input3FarCutoff.continuous_radius p).measurable.div_const _))).smul (Input3ExteriorPhysical.measurable i p)).norm.indicator (measurable_band p w)
  obtain ⟨hg,hv⟩ := Input3MovingHeights.near_mass y hw
  have K := Input3SourceMajorant.bound f hf (fun q => indicator_nonneg (fun _ _ => norm_nonneg _) q)
    (fun s => G*Input3MovingHeights.near y w s) (hg.const_mul G) (fun s => mul_nonneg hG (Input3MovingHeights.near_nn ..))
  have hn : ∀ᵐ s : ℝ, s≠y := by rw [ae_iff];simp
  have ans := K (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,ae_restrict_of_ae hn] with s hs neu
    have neq : p 3≠s := Ne.symm neu
    by_cases h : |y-s|≤w
    · have eq (r : Space) : f (pt r s)=‖far ζ i p (pt r s)‖ := indicator_of_mem (show pt r s∈band p w by simpa only [band,mem_setOf_eq,pt_height,y] using h) _
      simp only [eq]
      refine ⟨?_,?_⟩
      · unfold IntegrableOn;rw [←cube_eq_Dcell];exact integrableOn_Q_of_continuous 3 (slice_cont hζ i hp hs.1 hs.2 neq).norm
      · have hh := mul_le_mul_of_nonneg_left (H i p hp s hs.1 hs.2 neq) (inv_nonneg.mpr hs.1.le)
        apply hh.trans
        have hratio : s⁻¹*(min y s)≤1 := (inv_mul_le_iff₀ hs.1).mpr (by simpa only [mul_one,one_mul] using min_le_right y s)
        rw [Input3MovingHeights.near_eq (y:=y) (s:=s) (d:=w) (Ne.symm neu) h]
        change s⁻¹*(G*min y s*|y-s|^(-(2/3):ℝ))≤G*|y-s|^(-(2/3):ℝ)
        nlinarith only [mul_le_mul_of_nonneg_right hratio (show 0≤G*|y-s|^(-(2/3):ℝ) by positivity)]
    · have eq (r : Space) : f (pt r s)=0 := indicator_of_not_mem (show pt r s∉band p w by simpa only [band,mem_setOf_eq,pt_height,y] using h) _
      simp only [eq,integrableOn_zero,integral_zero,mul_zero,true_and]
      exact mul_nonneg hG (Input3MovingHeights.near_nn ..))
  rw [←integral_indicator (measurable_band p w)]
  apply ans.2.trans_eq
  rw [integral_const_mul,hv,Real.div_rpow hw.le hy.le]
  dsimp only [G];rw [Real.rpow_neg hy.le];ring

end Input3MovingWindow
