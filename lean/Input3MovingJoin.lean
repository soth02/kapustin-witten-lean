import Input3HorizontalSegment
import Input3MovingWindow
import Input3MovingCutoffMass
import Input3MovingFarIntegrability
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes
open MWLitSmoothCutoffAdmissibility1197 Input3MovingWindow
set_option autoImplicit false
noncomputable section
namespace Input3MovingJoin

theorem expansion (ζ : ℝ → ℝ) (i : Fin 5) (p b q : Point) :
    ‖far ζ i p q-far ζ i b q‖ ≤ Input3HorizontalSegment.raw ζ i p b q+
      |ζ (rT p q/p 3)-ζ (rT b q/b 3)| * ‖physical i p q‖ := by
  let u := ζ (rT p q/p 3)
  let v := ζ (rT b q/b 3)
  let P := physical i p q
  let Q := physical i b q
  have eq : (1-u) • P-(1-v) • Q=(1-v) • (P-Q)+(v-u) • P := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,smul_sub,sub_smul,one_smul];abel
  change ‖(1-u) • P-(1-v) • Q‖≤|1-v| * ‖P-Q‖+|u-v| * ‖P‖
  rw [eq]
  apply (norm_add_le _ _).trans
  exact add_le_add (by simpa only [Real.norm_eq_abs] using norm_smul_le (1-v) (P-Q))
    (by simpa only [Real.norm_eq_abs,abs_sub_comm v u] using norm_smul_le (v-u) P)

theorem bound {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧
    ∀ (i : Fin 5) {p b : Point}, p∈KWMW272.Slab → b∈KWMW272.Slab → ∀ {w D : ℝ}, 0<w →
    w≤p 3/2048 → rT p b≤2*w →
    IntegrableOn (Input3HorizontalSegment.raw ζ i p b) (band p (2*w))ᶜ sourceMeasure →
    (∫ q in (band p (2*w))ᶜ,Input3HorizontalSegment.raw ζ i p b q ∂sourceMeasure)≤D*(w/p 3)^(1/3:ℝ) →
    (∫ q,‖far ζ i p q-far ζ i b q‖ ∂sourceMeasure)≤(C+D)*(w/p 3)^(1/3:ℝ) := by
  obtain ⟨A,hA,H⟩ := mass hζ
  obtain ⟨E,hE,J⟩ := Input3MovingCutoffMass.change_mass hζ
  obtain ⟨_,_,hf⟩ := Input3EntireFarMoment.first hζ
  obtain ⟨_,_,hi⟩ := Input3MovingFarIntegrability.pairs hζ
  let C := A*((2:ℝ)^(1/3:ℝ)+(8:ℝ)^(1/3:ℝ))+2*E
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro i p b hp hb w D hw hsmall hdist hraw hrbound
  let y := p 3
  let Y := b 3
  let Z := (w/y)^(1/3:ℝ)
  have hy : 0<y := hp.1
  have hY : 0<Y := hb.1
  have hd : rT p b ≤ (1/1024)*p 3 := by linarith
  have ht := (radius_coords p b).2
  have hyy : y≤2*Y := by change |y-Y|≤rT p b at ht;change w≤y/2048 at hsmall;linarith [(abs_le.mp ht).2]
  have hsub : band p (2*w) ⊆ band b (4*w) := by
    intro q hq
    change |p 3-q 3|≤2*w at hq
    change |b 3-q 3|≤4*w
    have he := abs_sub_le (b 3) (p 3) (q 3)
    rw [abs_sub_comm (b 3) (p 3)] at he;linarith
  have v1 := H i p hp (2*w) (by positivity)
  have e1 : (2*w/p 3)^(1/3:ℝ)=(2:ℝ)^(1/3:ℝ)*Z := by
    rw [show 2*w/p 3=2*(w/y) by dsimp [y];ring,Real.mul_rpow (by norm_num) (div_nonneg hw.le hy.le)]
  rw [e1] at v1
  have e2 : (4*w/Y)^(1/3:ℝ)≤(8:ℝ)^(1/3:ℝ)*Z := by
    rw [←Real.mul_rpow (by norm_num) (div_nonneg hw.le hy.le)]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [div_le_iff₀ hY,show 8*(w/y)*Y=8*w*Y/y by ring,le_div_iff₀ hy]
    nlinarith only [mul_le_mul_of_nonneg_left hyy hw.le]
  have v2 := (integral_mono_measure (Measure.restrict_mono hsub le_rfl) (Filter.Eventually.of_forall (fun q => norm_nonneg (far ζ i b q))) (hf i b hb).1.integrableOn).trans
    ((H i b hb (4*w) (by positivity)).trans (mul_le_mul_of_nonneg_left e2 hA.le))
  let f := fun q => ‖far ζ i p q-far ζ i b q‖
  have whole := (hi i p b hp hb).1
  have vp : (∫ q in band p (2*w),f q ∂sourceMeasure)≤A*((2:ℝ)^(1/3:ℝ)+(8:ℝ)^(1/3:ℝ))*Z := by
    apply (integral_mono whole.integrableOn ((hf i p hp).1.integrableOn.add (hf i b hb).1.integrableOn) (fun q => norm_sub_le _ _)).trans
    simp only [Pi.add_apply]
    rw [integral_add (hf i p hp).1.integrableOn (hf i b hb).1.integrableOn]
    nlinarith only [v1,v2]
  let g (q : Point) := |ζ (rT p q/p 3)-ζ (rT b q/b 3)| * ‖physical i p q‖
  obtain ⟨hgi,hgb⟩ := J i hp hb hd
  have hpow : w/y≤Z := Real.self_le_rpow_of_le_one (div_nonneg hw.le hy.le) ((div_le_one hy).2 (by change w≤y/2048 at hsmall;linarith)) (by norm_num)
  have vg : (∫ q in (band p (2*w))ᶜ,g q ∂sourceMeasure)≤2*E*Z := by
    apply (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall (fun q => mul_nonneg (abs_nonneg _) (norm_nonneg _))) hgi).trans
    apply hgb.trans
    have h := div_le_div_of_nonneg_right hdist hy.le
    change E*(rT p b/y)≤2*E*Z
    calc
      _ ≤ E*(2*w/y) := mul_le_mul_of_nonneg_left h hE.le
      _ = (2*E)*(w/y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have vc : (∫ q in (band p (2*w))ᶜ,f q ∂sourceMeasure)≤D*Z+2*E*Z := by
    apply (integral_mono whole.integrableOn (hraw.add hgi.integrableOn) (expansion ζ i p b)).trans
    simp only [Pi.add_apply]
    rw [integral_add hraw hgi.integrableOn]
    exact add_le_add hrbound vg
  rw [←integral_add_compl (measurable_band p (2*w)) whole]
  change (∫ q in band p (2*w),f q ∂sourceMeasure)+(∫ q in (band p (2*w))ᶜ,f q ∂sourceMeasure)≤(C+D)*Z
  dsimp only [C];linarith only [vp,vc]

end Input3MovingJoin
