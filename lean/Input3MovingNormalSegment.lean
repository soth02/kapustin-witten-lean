import Input3MovingNormalFTC
import Input3MovingNormalSlice
import Input3MovingNormalScales
import Input3MovingHeightChart
import Input3MovingMask

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceBand
open Input3HolderRadial Input3SeparatedKernel MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

noncomputable def mask (ζ : ℝ → ℝ) (p q : Point) := |1-ζ (rT p q/p 3)|
noncomputable def held (ζ : ℝ → ℝ) (i : Fin 5) (p p' q : Point) :=
  mask ζ p' q*‖physical i p q-physical i p' q‖

theorem major_nn {p q : Point} (hy : 0<p 3) : 0≤major p q := by
  dsimp [major,mag];positivity

theorem residual_nn : 0≤residualNorm := by dsimp [residualNorm];positivity

theorem segment_slice {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ A : ℝ, 0≤A ∧ ∀ (i : Fin 5) (x : Space) (y Y s : ℝ),
    0<y → y<4 → 0<Y → Y<4 → 0<s → s<4 → |Y-y|≤y/1024 → 2*|Y-y| < |y-s| →
      (∫ r in Input3SourceModes.Dcell, held ζ i (pt x y) (pt x Y) (pt r s)) ≤
        A*|Y-y| * y^(-(1/3):ℝ)*((y⁻¹+|y-s|⁻¹)*min y s*|y-s|^(-(2/3):ℝ)) := by
  obtain ⟨B,hB,H⟩ := major_slice
  let K := 2*(128:ℝ)^(1/3:ℝ)*residualNorm
  have hK : 0≤K := by dsimp [K];exact mul_nonneg (by positivity) residual_nn
  refine ⟨K*8*B,by positivity,?_⟩
  intro i x y Y s hy hy4 hY hY4 hs hs4 hstep hfar
  let d := |Y-y|
  let m := fun r => mask ζ (pt x Y) (pt r s)
  let f := fun (t : ℝ) (r : Space) => physical i (pt x t) (pt r s)
  let D := fun (t : ℝ) (r : Space) => heightD i (pt x t) (pt r s)
  let W := fun (t : ℝ) (r : Space) => K*y^(-(1/3):ℝ)*(weight (pt x t) s r*major (pt x t) (pt r s))
  let P := (y⁻¹+|y-s|⁻¹)*min y s*|y-s|^(-(2/3):ℝ)
  let A := min y Y
  let Z := max y Y
  have hab : A≤Z := min_le_max
  have bounds {t : ℝ} (ht : t∈Icc A Z) : t∈Ioo (0:ℝ) 4 ∧ t≠s ∧ |Y-t|≤Y/128 := by
    have hmin : 0<A := lt_min hy hY
    have hmax : Z<4 := max_lt hy4 hY4
    have del : |Y-t|≤d ∧ |y-t|≤d := by
      rcases le_total y Y with h|h
      · simp only [A,Z,min_eq_left h,max_eq_right h,mem_Icc] at ht
        simp only [d,abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr ht.1)]
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
      · simp only [A,Z,min_eq_right h,max_eq_left h,mem_Icc] at ht
        simp only [d,abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    refine ⟨⟨hmin.trans_le ht.1,ht.2.trans_lt hmax⟩,?_,?_⟩
    · rintro rfl
      change 2*d < |y-t| at hfar
      linarith [del.2,abs_nonneg (Y-y)]
    · change d≤y/1024 at hstep
      have e := (abs_le.mp hstep).1
      linarith [del.1]
  have contMask : Continuous m := by
    have hP : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
    exact (continuous_const.sub (hζ.1.continuous.comp (((Input3FarCutoff.continuous_radius _).comp hP).div_const _))).abs
  have Fc {t : ℝ} (ht : t∈Icc A Z) : Continuous (f t) :=
    Input3MovingOperators.slice_physical_cont i ((pt_slab ..).mpr (bounds ht).1) hs hs4
      (by simpa only [pt_height] using (bounds ht).2.1)
  have hf := integrable_cell (contMask.mul (((Fc (t:=Z) ⟨hab,le_rfl⟩).sub (Fc (t:=A) ⟨le_rfl,hab⟩)).norm))
  have hdiag : (∫ r in Input3SourceModes.Dcell, m r*‖f Z r-f A r‖) ≤
      (Z-A)*(K*y^(-(1/3):ℝ)*(8*B*P)) := by
    apply integrate_segment f D m W hab (fun _ => abs_nonneg _) hf
    · exact fun r t ht => at_height (bounds ht).1.1 (bounds ht).1.2 ((pt_slab ..).mpr ⟨hs,hs4⟩)
        (by simpa only [pt_height] using (bounds ht).2.1) i
    · intro r t ht
      have cm : ContinuousAt (fun v : ℝ => (v,r)) t := (continuous_id.prodMk continuous_const).continuousAt
      have cd := (chart_D (x:=x) (u:=(t,r)) i (bounds ht).1.1 (bounds ht).1.2 hs hs4 (bounds ht).2.1).comp (f:=fun v : ℝ => (v,r)) cm
      exact cd.continuousWithinAt
    · intro u hu
      have hweight := ((radial_joint.comp (chart_maps x s)).rpow_const (fun _ => Or.inr (by norm_num : (0:ℝ)≤1/3))).continuousAt (x:=u)
      exact (continuousAt_const.mul (hweight.mul (chart_major (bounds hu.1).1.1 (bounds hu.1).1.2 hs hs4 (bounds hu.1).2.1))).continuousWithinAt
    · intro r t ht
      have hm := Input3MovingMask.transported hζ (x:=pt x Y) (z:=pt x t) (q:=pt r s)
        (by simpa only [pt_height] using hY) (by rw [pt_radius,pt_height];exact (bounds ht).2.2)
      have HY : Y^(-(1/3):ℝ) ≤ 2*y^(-(1/3):ℝ) := half_power hy (by linarith [(abs_le.mp hstep).1]) (by norm_num) (by norm_num)
      have hp : 0≤(128:ℝ)^(1/3:ℝ) := by positivity
      have hw := weight_nn (pt x t) s r
      change m r ≤ (128:ℝ)^(1/3:ℝ)*Y^(-(1/3):ℝ)*weight (pt x t) s r at hm
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HY hp) hw
      have hd := major_bound (p:=pt x t) (q:=pt r s) i (by simpa only [pt_height] using (bounds ht).1.1)
      have bd := mul_le_mul (hm.trans hh) hd (norm_nonneg _) (by positivity)
      exact bd.trans_eq (by dsimp only [W,K,D];ring)
    · intro t ht
      have h := H (pt x t) ((pt_slab ..).mpr (bounds ht).1) s hs hs4 (by simpa only [pt_height] using (bounds ht).2.1)
      simp only [pt_height] at h
      have hc := compare hy hs hstep hfar ht
      have edge : 8*(y⁻¹+|y-s|⁻¹)*min y s*|y-s|^(-(2/3):ℝ)=8*P := by dsimp [P];ring
      rw [edge] at hc
      have fact := (mul_le_mul_of_nonneg_left hc hB.le)
      dsimp only [W]
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact h.trans (by nlinarith only [fact])
  have delta : Z-A=d := by dsimp [Z,A,d];rw [max_sub_min_eq_abs,abs_sub_comm]
  rw [delta] at hdiag
  have eq (r : Space) : held ζ i (pt x y) (pt x Y) (pt r s)=m r*‖f Z r-f A r‖ := by
    rcases le_total y Y with h|h
    · simp only [held,m,f,Z,A,max_eq_right h,min_eq_left h,norm_sub_rev]
    · simp only [held,m,f,Z,A,max_eq_left h,min_eq_right h]
  simp_rw [eq]
  exact hdiag.trans_eq (by dsimp [d,P];ring)

end Input3MovingNormal
