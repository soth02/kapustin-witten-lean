import Input3HorizontalSegment
import Input3MovingWindow
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial CubeOrthogonality1160
open MWLitSmoothCutoffAdmissibility1197 Input3NearSlope Input3HorizontalPath Input3MovingWindow
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalTail

theorem estimate {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (p : Point), p∈KWMW272.Slab → ∀ {a w : ℝ}, 0<w → w≤p 3/2048 → |a|≤w →
    let f := Input3HorizontalSegment.raw ζ i p (step p j a 1)
    IntegrableOn f (band p (2*w))ᶜ sourceMeasure ∧
    (∫ q in (band p (2*w))ᶜ, f q ∂sourceMeasure)≤C*(w/p 3)^(1/3:ℝ) := by
  obtain ⟨A,hA,H⟩ := Input3HorizontalSegment.integral hζ
  refine ⟨3*A,by positivity,?_⟩
  intro i j p hp a w hw hsmall ha
  let y := p 3
  let b := step p j a 1
  let f := Input3HorizontalSegment.raw ζ i p b
  let K := A*w*y^(-(1/3):ℝ)
  have hy : 0<y := hp.1
  have hK : 0≤K := by dsimp only [K];positivity
  have hm := (measurable_band p (2*w)).compl
  let g := (band p (2*w))ᶜ.indicator f
  have hg : Measurable g := (Input3HorizontalSegment.measurable hζ i p b).indicator hm
  obtain ⟨hI,hval⟩ := Input3MovingHeights.tail_mass y hw
  obtain ⟨hi,hv⟩ := Input3SourceMajorant.bound g hg
    (fun q => indicator_nonneg (fun _ _ => Input3HorizontalSegment.nonnegative ..) q)
    (fun s => K*Input3MovingHeights.tail y w s) (hI.const_mul K) (fun s => mul_nonneg hK (Input3MovingHeights.tail_nn _ hw.le _)) (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
      by_cases h : 2*w < |y-s|
      · have hn : y≠s := by intro e;rw [e,sub_self,abs_zero] at h;linarith
        have hz (r : Space) : g (pt r s)=f (pt r s) := indicator_of_mem (show pt r s∈(band p (2*w))ᶜ from
          fun hh => (not_le.mpr h) (by simpa only [band,mem_setOf_eq,pt_height,y] using hh)) _
        simp only [hz]
        refine ⟨?_,?_⟩
        · unfold IntegrableOn;rw [←cube_eq_Dcell]
          exact integrableOn_Q_of_continuous 3 (Input3HorizontalSegment.raw_cont hζ i hp (slab hp j a 1) hs.1 hs.2 hn (by simpa only [b,height] using hn))
        · have hdis := H i j p hp a (by linarith [hp.1]) s hs.1 hs.2 hn
          apply (mul_le_mul_of_nonneg_left hdis (inv_nonneg.mpr hs.1.le)).trans
          let d := |y-s|
          have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
          rw [Input3MovingHeights.tail_eq hw.le (show w < |y-s| by linarith)]
          have hpow : d⁻¹*d^(-(2/3):ℝ)=d^(-(5/3):ℝ) := by rw [←Real.rpow_neg_one,←Real.rpow_add hd];congr 1;norm_num
          have hratio : min y s/s≤1 := (div_le_one hs.1).mpr (min_le_right ..)
          have hprod : |a| * (min y s/s)≤w := (mul_le_of_le_one_right (abs_nonneg _) hratio).trans ha
          change s⁻¹*(A*|a| * y^(-(1/3):ℝ)*(min y s/d)*d^(-(2/3):ℝ))≤K*d^(-(5/3):ℝ)
          rw [←hpow]
          dsimp only [K]
          have mult := mul_le_mul_of_nonneg_right hprod (show 0≤A*y^(-(1/3):ℝ)*d⁻¹*d^(-(2/3):ℝ) by positivity)
          simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using mult
      · have hz (r : Space) : g (pt r s)=0 := indicator_of_not_mem (show pt r s∉(band p (2*w))ᶜ from fun hh =>
          hh (show pt r s∈band p (2*w) by simpa only [band,mem_setOf_eq,pt_height,y] using le_of_not_gt h)) _
        simp only [hz,integrableOn_zero,integral_zero,mul_zero,true_and]
        exact mul_nonneg hK (Input3MovingHeights.tail_nn _ hw.le _))
  refine ⟨(integrable_indicator_iff hm).mp hi,?_⟩
  rw [←integral_indicator hm]
  apply hv.trans_eq
  rw [integral_const_mul,hval,Real.div_rpow hw.le hy.le]
  have hpow : w*w^(-(2/3):ℝ)=w^(1/3:ℝ) := by nth_rw 1 [←Real.rpow_one w];rw [←Real.rpow_add hw];congr 1;norm_num
  dsimp only [K];rw [Real.rpow_neg hy.le]
  calc
    _ = (3*A*(y^(1/3:ℝ))⁻¹)*(w*w^(-(2/3):ℝ)) := by ring
    _ = _ := by rw [hpow];ring

end Input3HorizontalTail
