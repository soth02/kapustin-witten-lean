import Input3HorizontalPath
import Input3MovingPathFTC
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial CubeOrthogonality1160
open MWLitSmoothCutoffAdmissibility1197 Input3NearSlope Input3HorizontalPath
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalSegment

noncomputable def raw (ζ : ℝ → ℝ) (i : Fin 5) (p b q : Point) :=
  |1-ζ (rT b q/b 3)| * ‖physical i p q-physical i b q‖

theorem nonnegative (ζ : ℝ → ℝ) (i : Fin 5) (p b q : Point) : 0≤raw ζ i p b q := mul_nonneg (abs_nonneg _) (norm_nonneg _)
theorem measurable {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) (p b : Point) : Measurable (raw ζ i p b) :=
  (continuous_abs.comp (continuous_const.sub (hζ.1.continuous.comp ((Input3FarCutoff.continuous_radius b).div_const _)))).measurable.mul
    ((Input3ExteriorPhysical.measurable i p).sub (Input3ExteriorPhysical.measurable i b)).norm

theorem raw_cont {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) {p b : Point}
    (hp : p∈KWMW272.Slab) (hb : b∈KWMW272.Slab) {s : ℝ} (hs : 0<s) (hs4 : s<4) (hn : p 3≠s) (hn' : b 3≠s) :
    Continuous (fun r => raw ζ i p b (pt r s)) := by
  have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
  exact (continuous_abs.comp (continuous_const.sub (hζ.1.continuous.comp (((Input3FarCutoff.continuous_radius b).comp hpt).div_const _)))).mul
    ((Input3MovingOperators.slice_physical_cont i hp hs hs4 hn).sub (Input3MovingOperators.slice_physical_cont i hb hs hs4 hn')).norm

attribute [local irreducible] physical freqOp

theorem integral {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (p : Point), p∈KWMW272.Slab → ∀ a : ℝ, |a|≤p 3/256 →
    ∀ s : ℝ, 0<s → s<4 → p 3≠s →
    (∫ r in Dcell, raw ζ i p (step p j a 1) (pt r s))≤
      C*|a| * (p 3)^(-(1/3):ℝ)*(min (p 3) s/|p 3-s|)*|p 3-s|^(-(2/3):ℝ) := by
  obtain ⟨B,hB,H⟩ := Input3MovingOperators.gradients
  refine ⟨(128:ℝ)^(1/3:ℝ)*B,by positivity,?_⟩
  intro i j p hp a ha s hs hs4 hn
  let y := p 3
  let b := step p j a 1
  let x := step p j a
  let d := |p 3-s|
  let K := (128:ℝ)^(1/3:ℝ)*y^(-(1/3):ℝ)
  let G (v : ℝ × Space) := (rT (x v.1) (pt v.2 s))^(1/3:ℝ)*‖freqOp i j (x v.1) (pt v.2 s)‖
  have hy : 0<y := hp.1
  have hK : 0≤K := by dsimp only [K];positivity
  have hb : b∈KWMW272.Slab := slab hp j a 1
  have hN : b 3≠s := by simpa only [b,height] using hn
  have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
  have hf := freq_joint i j j hp a hs hs4 hn
  have hG : Continuous G := ((continuous_pair_radius.comp (((continuous_step p j a).comp continuous_fst).prodMk (hpt.comp continuous_snd))).rpow_const
    (fun _ => Or.inr (by norm_num : (0:ℝ)≤1/3))).mul hf.norm
  have hav := Input3MovingPathFTC.average G hG (B:=B*(min y s/d)*d^(-(2/3):ℝ)) (fun t _ => by
    rw [cube_eq_Dcell];simpa only [G,x,y,d,height] using H i j (x t) (slab hp j a t) s hs hs4 (by simpa only [x,height] using hn))
  have hg (r : Space) : raw ζ i p b (pt r s)≤(K*|a|)*(∫ t in Ioc (0:ℝ) 1,G (t,r)) := by
    let q := pt r s
    let M := |1-ζ (rT b q/b 3)|
    let D (t : ℝ) := a • freqOp i j (x t) q
    have ht : Continuous (fun t : ℝ => (t,r)) := continuous_id.prodMk continuous_const
    have hc : Continuous D := (hf.comp ht).const_smul a
    have h := Input3MovingPathFTC.line (fun t => physical i (x t) q) D hc (fun t => derivative i j hp ((pt_slab _ _).mpr ⟨hs,hs4⟩) (by simpa only [q,pt_height] using hn) a t)
    change M*‖physical i p q-physical i b q‖≤_
    have h0 : x 0=p := zero p j a
    change ‖physical i (x 0) q-physical i b q‖≤_ at h
    rw [h0] at h
    apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_mono_ae
      ((continuous_const.mul hc.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((continuous_const.mul (hG.comp ht)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    have hm := Input3MovingMask.transported hζ hb.1 (q:=q)
      (show rT b (x t)≤b 3/128 by rw [show b 3=p 3 from height p j a 1];exact (radius_bound p j a ⟨ht.1.le,ht.2⟩).trans (by linarith))
    change M≤(128:ℝ)^(1/3:ℝ)*(b 3)^(-(1/3):ℝ)*(rT (x t) q)^(1/3:ℝ) at hm
    rw [show b 3=p 3 from height p j a 1] at hm
    apply (mul_le_mul hm (norm_smul_le a (freqOp i j (x t) q)) (norm_nonneg _) (mul_nonneg hK (Real.rpow_nonneg (Real.sqrt_nonneg _) _))).trans_eq
    rw [Real.norm_eq_abs];dsimp only [G,q,K,y,Function.comp_apply];ring
  rw [←cube_eq_Dcell]
  have hi := integrableOn_Q_of_continuous 3 (raw_cont hζ i hp hb hs hs4 hn hN)
  apply (integral_mono hi (hav.1.const_mul (K*|a|)) hg).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hav.2 (mul_nonneg hK (abs_nonneg _))).trans_eq (by dsimp only [K,y,d];ring)

end Input3HorizontalSegment
