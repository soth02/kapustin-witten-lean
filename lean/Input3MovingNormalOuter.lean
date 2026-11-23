import Input3MovingNormalSegment
import Input3MovingWindow
import Input3SourceMajorant

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3HolderRadial
open Input3SourceBand Input3SeparatedKernel Input3MovingWindow Input3MovingHeights MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

theorem held_measurable {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) (p b : Point) :
    Measurable (held ζ i p b) :=
  ((continuous_const.sub (hζ.1.continuous.comp ((Input3FarCutoff.continuous_radius b).div_const _))).abs.measurable).mul
    (((Input3ExteriorPhysical.measurable i p).sub (Input3ExteriorPhysical.measurable i b)).norm)

theorem outer {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ D : ℝ, 0≤D ∧ ∀ (i : Fin 5) (x : Space) (y Y : ℝ), 0<y → y<4 → 0<Y → Y<4 →
    0 < |Y-y| → |Y-y|≤y/1024 →
    let p := pt x y
    let b := pt x Y
    let w := |Y-y|
    IntegrableOn (held ζ i p b) (band p (2*w))ᶜ sourceMeasure ∧
    (∫ q in (band p (2*w))ᶜ, held ζ i p b q ∂sourceMeasure)≤D*(w/y)^(1/3:ℝ) := by
  obtain ⟨A,hA,h⟩ := segment_slice hζ
  refine ⟨12*A,by positivity,?_⟩
  intro i x y Y hy hy4 hY hY4 hw hsml
  let p := pt x y
  let b := pt x Y
  let w := |Y-y|
  let f := (band p (2*w))ᶜ.indicator (held ζ i p b)
  let K := A*w*y^(-(1/3):ℝ)
  let G := fun s => K*(y⁻¹*value y s+tail y w s)
  have hK : 0≤K := by dsimp [K,w];positivity
  have heW : 0<w := hw
  have ha := (measurable_band p (2*w)).compl
  have hi : Integrable G := (((value_mass hy).1.const_mul (y⁻¹)).add (tail_mass y heW).1).const_mul K
  have hnG (s : ℝ) : 0≤G s := mul_nonneg hK (add_nonneg (mul_nonneg (inv_nonneg.mpr hy.le) (value_nn hy.le _)) (tail_nn _ heW.le _))
  have P := Input3SourceMajorant.bound f ((held_measurable hζ i p b).indicator ha)
    (fun q => indicator_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) q)
    G hi hnG
  have ans := P (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with s hs
    by_cases hd : 2*w < |y-s|
    · have outside (r : Space) : pt r s∈(band p (2*w))ᶜ := by
        change ¬ |p 3-pt r s 3|≤2*w
        simpa only [p,pt_height,not_le] using hd
      have eq (r : Space) : f (pt r s) = held ζ i p b (pt r s) := indicator_of_mem (outside r) _
      simp only [eq]
      have hn : y≠s := sub_ne_zero.mp (abs_pos.mp (by linarith only [hd,heW]))
      have hn' : Y≠s := by rintro rfl; rw [abs_sub_comm y Y] at hd;change 2*w < w at hd;linarith
      have hp : p∈KWMW272.Slab := (pt_slab ..).mpr ⟨hy,hy4⟩
      have hb : b∈KWMW272.Slab := (pt_slab ..).mpr ⟨hY,hY4⟩
      have hz : Continuous (fun r : Space => mask ζ b (pt r s)) := 
        (continuous_const.sub (hζ.1.continuous.comp (((Input3FarCutoff.continuous_radius b).comp
          (continuous_pt.comp (continuous_const.prodMk continuous_id))).div_const _))).abs
      refine ⟨integrable_cell (hz.mul (((Input3MovingOperators.slice_physical_cont i hp hs.1 hs.2 hn).sub
        (Input3MovingOperators.slice_physical_cont i hb hs.1 hs.2 hn')).norm)),?_⟩
      have h0 := (mul_le_mul_of_nonneg_left (h i x y Y s hy hy4 hY hY4 hs.1 hs.2 hsml hd) (inv_nonneg.mpr hs.1.le))
      apply h0.trans
      have hx := mul_le_mul_of_nonneg_left (divide_slice hy hs.1 heW (by linarith : w < |y-s|)) hK
      dsimp only [K,G,w] at hx ⊢
      nlinarith only [hx]
    · have eq (r : Space) : f (pt r s) = 0 := indicator_of_not_mem (show pt r s ∉ (band p (2*w))ᶜ by
          change ¬¬ |p 3-pt r s 3|≤2*w
          simpa only [p,pt_height,not_not] using (le_of_not_gt hd)) _
      simp only [eq,integrableOn_zero,integral_zero,mul_zero,true_and]
      exact hnG s)
  change IntegrableOn (held ζ i p b) (band p (2*w))ᶜ sourceMeasure ∧ _ 
  refine ⟨(integrable_indicator_iff ha).mp ans.1,?_⟩
  rw [← integral_indicator ha]
  apply ans.2.trans
  dsimp only [G]
  rw [integral_const_mul,integral_add ((value_mass hy).1.const_mul _) (tail_mass y heW).1,integral_const_mul,
    (value_mass hy).2,(tail_mass y heW).2]
  have hh := mul_le_mul_of_nonneg_left (integrated_scale hy heW (by change w≤y/1024 at hsml;linarith)) hA
  dsimp only [K]
  nlinarith only [hh]

end Input3MovingNormal
