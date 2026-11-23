import Input3MovingHeights
import Input3MovingOperators
import Input3MovingMask
import Input3SourceMajorant
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial CubeOrthogonality1160
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3MovingCutoffMass

theorem weighted_value : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab →
    Integrable (fun q => (rT p q)^(1/3:ℝ)*‖physical i p q‖) sourceMeasure ∧
    (∫ q, (rT p q)^(1/3:ℝ)*‖physical i p q‖ ∂sourceMeasure)≤C*(p 3)^(1/3:ℝ) := by
  obtain ⟨A,hA,H⟩ := Input3MovingOperators.values
  refine ⟨9*A,by positivity,?_⟩
  intro i p hp
  let y := p 3
  let f (q : Point) := (rT p q)^(1/3:ℝ)*‖physical i p q‖
  have hf : Measurable f := (((Input3FarCutoff.continuous_radius p).rpow_const (fun _ => Or.inr (by norm_num))).measurable).mul
    (Input3ExteriorPhysical.measurable i p).norm
  have h0 (q : Point) : 0≤f q := mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (norm_nonneg _)
  obtain ⟨hi,hv⟩ := Input3MovingHeights.value_mass hp.1
  have ans := Input3SourceMajorant.bound f hf h0 (fun s => A*Input3MovingHeights.value y s) (hi.const_mul A)
    (fun s => mul_nonneg hA.le (Input3MovingHeights.value_nn hp.1.le s)) (by
      have hn : ∀ᵐ s : ℝ, s≠y := by rw [ae_iff];simp
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo,ae_restrict_of_ae hn] with s hs neu
      have neq : p 3≠s := Ne.symm neu
      refine ⟨?_,?_⟩
      · unfold IntegrableOn;rw [←cube_eq_Dcell]
        have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
        exact integrableOn_Q_of_continuous 3 (((((Input3FarCutoff.continuous_radius p).comp hpt).rpow_const
          (fun _ => Or.inr (by norm_num : (0:ℝ)≤1/3)))).mul (Input3MovingOperators.slice_physical_cont i hp hs.1 hs.2 neq).norm)
      · apply (mul_le_mul_of_nonneg_left (H i p hp s hs.1 hs.2 neq) (inv_nonneg.mpr hs.1.le)).trans
        have v := mul_le_mul_of_nonneg_left (Input3MovingHeights.value_major hp.1 hs.1 neq) hA.le
        change s⁻¹*(A*min y s*|y-s|^(-(2/3):ℝ))≤A*Input3MovingHeights.value y s
        simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using v)
  refine ⟨ans.1,ans.2.trans_eq ?_⟩
  rw [integral_const_mul,hv];ring

theorem change_mass {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) {p p' : Point},
    p∈KWMW272.Slab → p'∈KWMW272.Slab → rT p p'≤(1/1024)*p 3 →
    let f := fun q => |ζ (rT p q/p 3)-ζ (rT p' q/p' 3)| * ‖physical i p q‖
    Integrable f sourceMeasure ∧ (∫ q,f q ∂sourceMeasure)≤C*(rT p p'/p 3) := by
  obtain ⟨A,hA,H⟩ := weighted_value
  obtain ⟨L,hL,K⟩ := Input3MovingMask.change hζ
  refine ⟨L*A,by positivity,?_⟩
  intro i p p' hp hp' hsmall
  let y := p 3
  let d := rT p p'
  have hy : 0<y := hp.1
  have hd : 0≤d := Real.sqrt_nonneg _
  let T := L*(d/y)*y^(-(1/3):ℝ)
  have hT : 0≤T := by dsimp only [T];positivity
  let f (q : Point) := |ζ (rT p q/p 3)-ζ (rT p' q/p' 3)| * ‖physical i p q‖
  let v (q : Point) := (rT p q)^(1/3:ℝ)*‖physical i p q‖
  have hcont (p : Point) : Continuous (fun q => ζ (rT p q/p 3)) := hζ.1.continuous.comp ((Input3FarCutoff.continuous_radius p).div_const _)
  have hf : Measurable f := (continuous_abs.comp ((hcont p).sub (hcont p'))).measurable.mul (Input3ExteriorPhysical.measurable i p).norm
  have hb (q : Point) : f q≤T*v q := by
    apply (mul_le_mul_of_nonneg_right (K hp hp' hsmall q) (norm_nonneg _)).trans_eq
    dsimp only [v,T,d,y];ring
  have hi := (H i p hp).1.const_mul T
  have hfi : Integrable f sourceMeasure := hi.mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f q from mul_nonneg (abs_nonneg _) (norm_nonneg _))];exact hb q)
  refine ⟨hfi,(integral_mono hfi hi hb).trans ?_⟩
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (H i p hp).2 hT).trans_eq
  have hc : y^(-(1/3):ℝ)*y^(1/3:ℝ)=1 := by rw [←Real.rpow_add hy,neg_add_cancel,Real.rpow_zero]
  change L*(d/y)*y^(-(1/3):ℝ)*(A*y^(1/3:ℝ))=L*A*(d/y)
  nlinarith only [congrArg (fun x : ℝ => L*A*(d/y)*x) hc]

end Input3MovingCutoffMass
