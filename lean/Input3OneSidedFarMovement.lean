import Input3OneSidedFarMass
import Input3HeightWeightedMotion
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWOneSided419
open Input3PhysicalKernel Input3Shell MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedFar

theorem moving_small {μ : ℝ} (hm : -1<μ) (hm' : μ<1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ K : ℝ, 0<K ∧ ∀ (i : Fin 5) (p p' : Point), p∈KWMW272.Slab → p'∈KWMW272.Slab →
    0<rT p p' → rT p p'≤p 3/2048 →
    let F := fun q => ‖row μ ζ i p q-row μ ζ i p' q‖
    Integrable F sourceMeasure ∧ (∫ q, F q ∂sourceMeasure) ≤ K*(rT p p'/p 3)^(1/3:ℝ) := by
  obtain ⟨C,hC,HC⟩ := relative_change
  obtain ⟨A,hA,HA⟩ := scalar_first hm hm' hζ
  obtain ⟨B,hB,HB⟩ := frozen_motion hm hm' hζ
  refine ⟨4*B+C*A,by positivity,?_⟩
  intro i p p' hp hp' hδ hc F
  let d := rT p p'/p 3
  have hd : 0<d := div_pos hδ hp.1
  have hd1 : d≤1 := (div_le_one hp.1).mpr (by linarith [hp.1])
  let P := fun q => Input3WeightedFar.weight μ (p 3) (q 3)*‖far ζ i p q-far ζ i p' q‖
  let Q := fun q => factor μ p' q*‖far ζ i p' q‖
  obtain ⟨hiP,bP⟩ := HB i p p' hp hp' hδ hc
  obtain ⟨hiQ,bQ⟩ := HA i p' hp'
  let G := fun q => 4*P q+(C*d)*Q q
  have hP' : Integrable (fun q => 4*P q) sourceMeasure := hiP.const_mul _
  have hQ' : Integrable (fun q => (C*d)*Q q) sourceMeasure := hiQ.const_mul _
  have hG : Integrable G sourceMeasure := hP'.add hQ'
  have hF : Measurable F := ((row_measurable hζ μ i p).sub (row_measurable hζ μ i p')).norm
  have hδy := (radius_coords p p').2
  have hzhalf : 2*p 3/3≤p' 3 := by linarith [(abs_le.mp hδy).2,hp.1]
  have hΔ : |factor μ p p'-1|≤C*d :=
    (HC μ _ _ hm.le hm'.le hp.1 hp.2.le hp'.1 hp'.2.le hzhalf).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by rwa [abs_sub_comm] : |p' 3-p 3|≤rT p p') hp.1.le) hC.le)
  have hdom : ∀ᵐ q ∂sourceMeasure, F q≤G q := by
    filter_upwards [Input3FiniteDimg.ae_cell] with q hcell
    let z := factor μ p' q
    let w := factor μ p q
    let M := far ζ i p q
    let N := far ζ i p' q
    have hz : 0≤z := Real.rpow_nonneg (div_pos (rS1_pos hcell.2.1) (rS1_pos hp'.1)).le _
    have hw : 0≤w := Real.rpow_nonneg (div_pos (rS1_pos hcell.2.1) (rS1_pos hp.1)).le _
    have hratio := ratio_le hm.le hm'.le hp.1 hcell.2.1 hp.2.le hcell.2.2.le
    have he : w-z=(factor μ p p'-1)*z := by dsimp only [w,z];rw [factor_mul μ hp hp' hcell.2];ring
    have hdif : |w-z|≤C*d*z := by rw [he,abs_mul,abs_of_nonneg hz]; exact mul_le_mul_of_nonneg_right hΔ hz
    have he' : w • M-z • N = w • (M-N)+(w-z) • N := by rw [smul_sub w M N,sub_smul w z N];abel
    change ‖w • M-z • N‖ ≤ _
    rw [he'];apply (norm_add_le ..).trans
    apply (add_le_add (norm_smul_le w (M-N)) (norm_smul_le (w-z) N)).trans
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hw]
    exact (add_le_add (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hdif (norm_nonneg _))).trans_eq (by dsimp only [G,P,Q,M,N,z];ring)
  have hi : Integrable F sourceMeasure := hG.mono' hF.aestronglyMeasurable
    (hdom.mono (fun q h => by rwa [Real.norm_eq_abs,abs_of_nonneg (show 0≤F q from norm_nonneg _)]))
  refine ⟨hi,(integral_mono_ae hi hG hdom).trans ?_⟩
  dsimp only [G]; rw [integral_add hP' hQ',integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left bP (by norm_num : (0:ℝ)≤4))
    (mul_le_mul_of_nonneg_left bQ (mul_nonneg hC.le hd.le))).trans
  calc
    _ = 4*B*d^(1/3:ℝ)+(C*A)*d := by ring
    _ ≤ 4*B*d^(1/3:ℝ)+(C*A)*d^(1/3:ℝ) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (linear_to_holder hd.le hd1) (mul_nonneg hC.le hA.le)) _
    _ = _ := by ring

end Input3OneSidedFar