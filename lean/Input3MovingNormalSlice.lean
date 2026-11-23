import Input3MovingNormalRows

open KWTargetPerturbation Input3PhysicalKernel Input3NearSlope Input3N2 Input3Shell
open MeasureTheory Set CubeOrthogonality1160 Input3HolderRadial
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

theorem integrable_cell {f : Space → ℝ} (hf : Continuous f) : IntegrableOn f Input3SourceModes.Dcell := by
  have hi : IntegrableOn f (Icc (fun _ : Fin 3 => (-3:ℝ)) (fun _ => 3)) := hf.continuousOn.integrableOn_compact isCompact_Icc
  apply hi.mono_set
  intro r hr
  exact ⟨fun j => (hr j (mem_univ _)).1,fun j => (hr j (mem_univ _)).2.le⟩

noncomputable def weight (p : Point) (s : ℝ) (r : Space) := (rT p (pt r s))^(1/3:ℝ)

theorem weight_cont (p : Point) (s : ℝ) : Continuous (weight p s) :=
  ((Input3FarCutoff.continuous_radius p).comp (Input3SourceBand.continuous_pt.comp
    (continuous_const.prodMk continuous_id))).rpow_const (fun _ => Or.inr (by norm_num))

theorem weight_nn (p : Point) (s : ℝ) (r : Space) : 0≤weight p s r := Real.rpow_nonneg (Real.sqrt_nonneg _) _

attribute [local irreducible] physical freqOp Input3SourceModes.Dcell rT pt

private theorem integral_parts {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) (G : Fin 3 → X → ℝ) (hF : Integrable f μ) (hG : ∀ j, Integrable (G j) μ) (v : ℝ) :
    (∫ r, v*f r+((G 0 r+G 1 r)+G 2 r) ∂μ) =
    v*(∫ r,f r ∂μ)+(((∫ r,G 0 r ∂μ)+(∫ r,G 1 r ∂μ))+(∫ r,G 2 r ∂μ)) := by
  have h01 : Integrable (fun r => G 0 r+G 1 r) μ := (hG 0).add (hG 1)
  have h012 : Integrable (fun r => (G 0 r+G 1 r)+G 2 r) μ := h01.add (hG 2)
  rw [integral_add (hF.const_mul v) h012,integral_const_mul,integral_add h01 (hG 2),integral_add (hG 0) (hG 1)]

/-- A simultaneous source-slice majorant for the actual five height derivatives.
The value-row contribution has a separate inverse evaluation height, as required on the upper collar. -/
theorem major_slice :
    ∃ C : ℝ, 0<C ∧ ∀ (p : Point), p∈KWMW272.Slab → ∀ s : ℝ, 0<s → s<4 → p 3≠s →
      (∫ r in Input3SourceModes.Dcell, weight p s r*major p (pt r s)) ≤
       C*((p 3)⁻¹+|p 3-s|⁻¹)*min (p 3) s*|p 3-s|^(-(2/3):ℝ) := by
  obtain ⟨V,hV,v⟩ := Input3MovingOperators.values
  obtain ⟨B,hB,b⟩ := Input3MovingOperators.gradients
  refine ⟨V+6*B,by positivity,?_⟩
  intro p hp s hs hs4 hn
  let w := weight p s
  let d := |p 3-s|
  let m := min (p 3) s
  let a := d^(-(2/3):ℝ)
  have hy := hp.1
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hm : 0<m := lt_min hy hs
  have ha : 0≤a := Real.rpow_nonneg hd.le _
  let f (r : Space) := w r*‖physical 4 p (pt r s)‖
  let g (i : Fin 5) (j : Fin 3) (r : Space) := w r*‖freqOp i j p (pt r s)‖
  let G (j : Fin 3) := fun r => g 0 j r+g 4 j r
  have fi : IntegrableOn f Input3SourceModes.Dcell := integrable_cell
    ((weight_cont p s).mul (Input3MovingOperators.slice_physical_cont 4 hp hs hs4 hn).norm)
  have gi (i : Fin 5) (j : Fin 3) : IntegrableOn (g i j) Input3SourceModes.Dcell := integrable_cell
    ((weight_cont p s).mul (Input3MovingOperators.slice_freq_cont i j hp hs hs4 hn).norm)
  have Gi (j : Fin 3) : IntegrableOn (G j) Input3SourceModes.Dcell := (gi 0 j).add (gi 4 j)
  have eq : (fun r => weight p s r*major p (pt r s)) =
      (fun r => (p 3)⁻¹*f r+((G 0 r+G 1 r)+G 2 r)) := by
    funext r;dsimp [w,f,g,G,major,mag];ring
  calc
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (congrFun eq))
    _ = _ := integral_parts f G fi Gi (p 3)⁻¹
    _ ≤ _ := ?_
  have vf : (∫ r in Input3SourceModes.Dcell,f r) ≤ V*m*a := v 4 p hp s hs hs4 hn
  have gf (j : Fin 3) : (∫ r in Input3SourceModes.Dcell,G j r) ≤ 2*B*(m/d)*a := by
    unfold G
    rw [integral_add (gi 0 j) (gi 4 j)]
    have h0 : (∫ r in Input3SourceModes.Dcell,g 0 j r)≤B*(m/d)*a := b 0 j p hp s hs hs4 hn
    have h4 : (∫ r in Input3SourceModes.Dcell,g 4 j r)≤B*(m/d)*a := b 4 j p hp s hs hs4 hn
    linarith
  change _ ≤ (V+6*B)*((p 3)⁻¹+d⁻¹)*m*a
  have hx := mul_le_mul_of_nonneg_left vf (inv_nonneg.mpr hy.le)
  have h1 := gf 0
  have h2 := gf 1
  have h3 := gf 2
  rw [div_eq_mul_inv] at h1 h2 h3
  nlinarith only [hx,h1,h2,h3,mul_nonneg (mul_nonneg (mul_nonneg hB.le (inv_nonneg.mpr hy.le)) hm.le) ha,
    mul_nonneg (mul_nonneg (mul_nonneg hV.le (inv_nonneg.mpr hd.le)) hm.le) ha]

end Input3MovingNormal
