import Input3MovingNormalSegment
import Input3WeightedFarCollars
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial Input3MovingNormal
set_option autoImplicit false
noncomputable section
namespace Input3ExteriorMove

theorem scale {y s : ℝ} (hy : 0<y) (hs : 0<s) (hc : 2*s≤y ∨ 2*y≤s) :
    max y s/2≤|y-s| ∧ 0 < |y-s| := by
  rcases hc with h|h
  · rw [max_eq_left (by linarith),abs_of_nonneg (by linarith)];constructor <;> linarith
  · rw [max_eq_right (by linarith),abs_of_nonpos (by linarith)];constructor <;> linarith

theorem cut_eq {ζ : ℝ → ℝ} (hζ : MWLitSmoothCutoffAdmissibility1197.ZetaAdmSmooth1197 ζ)
    {y s : ℝ} (hy : 0<y) (hs : 0<s) (hc : 2*s≤y ∨ 2*y≤s) {z q : Point}
    (hz : |z 3-y|≤y/1024) (hq : q 3=s) (i : Fin 5) :
    far ζ i z q=physical i z q ∧ |1-ζ (rT z q/z 3)|=1 := by
  have hZ : 0<z 3 := by linarith [(abs_le.mp hz).1]
  have ht := (radius_coords z q).2
  rw [hq] at ht
  have he : 1/32≤rT z q/z 3 := by
    apply (le_div_iff₀ hZ).2
    rcases hc with h|h
    · linarith [(abs_le.mp hz).1,(abs_le.mp hz).2,le_abs_self (z 3-s)]
    · linarith [(abs_le.mp hz).1,(abs_le.mp hz).2,neg_le_abs (z 3-s)]
  simp [far,hζ.2.2.2 _ he]

theorem gap_weight {d R : ℝ} (hd : 0<d) (h : d/2≤R) :
    1≤2*d^(-(1/3):ℝ)*R^(1/3:ℝ) := by
  have hR : 0<R := by linarith
  have hp := Real.rpow_le_rpow hd.le (show d≤2*R by linarith) (by norm_num : (0:ℝ)≤1/3)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hR.le] at hp
  have he : (2:ℝ)^(1/3:ℝ)≤2 := by convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (1/3:ℝ)≤1) using 1;norm_num
  have hu := mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hR (1/3:ℝ)).le
  rw [Real.rpow_neg hd.le,show 2*(d^(1/3:ℝ))⁻¹*R^(1/3:ℝ)=2*R^(1/3:ℝ)/d^(1/3:ℝ) by ring,le_div_iff₀ (Real.rpow_pos_of_pos hd _),one_mul]
  exact hp.trans hu

theorem mid_gap {y Y s t : ℝ} (hfar : 2*|Y-y| < |y-s|) (ht : t∈Icc (min y Y) (max y Y)) :
    |y-s|/2≤|t-s| := by
  have hv : |y-t|≤|Y-y| := by
    rcases le_total y Y with h|h
    · simp only [min_eq_left h,max_eq_right h,mem_Icc] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr h)];linarith [ht.2]
    · simp only [min_eq_right h,max_eq_left h,mem_Icc] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr h)];linarith [ht.1]
  linarith [abs_sub_le y t s]

theorem dir_scale {y s : ℝ} (hy : 0<y) (hs : 0<s) (hc : 2*s≤y ∨ 2*y≤s) :
    y^(-(1/3):ℝ)*(min y s/|y-s|)*|y-s|^(-(2/3):ℝ)≤4*y⁻¹*(min y s/max y s) := by
  let M := max y s
  let m := min y s
  let d := |y-s|
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have hm : 0<m := lt_min hy hs
  obtain ⟨hw,hd⟩ := scale hy hs hc
  have hdy : y/2≤d := (div_le_div_of_nonneg_right (le_max_left ..) (by norm_num : (0:ℝ)≤2)).trans hw
  have hratio : m/d≤2*(m/M) := by rw [show 2*(m/M)=2*m/M by ring,div_le_div_iff₀ hd hM]; nlinarith only [mul_le_mul_of_nonneg_left hw hm.le]
  have he := half_power hy hdy (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)≤1)
  have e : y^(-(1/3):ℝ)*y^(-(2/3):ℝ)=y⁻¹ := by rw [←Real.rpow_add hy];convert Real.rpow_neg_one y using 2;norm_num
  change y^(-(1/3):ℝ)*(m/d)*d^(-(2/3):ℝ)≤4*y⁻¹*(m/M)
  calc
    _ ≤ y^(-(1/3):ℝ)*(2*(m/M))*(2*y^(-(2/3):ℝ)) := by gcongr
    _ = _ := by rw [←e];ring

theorem normal_scale {y s : ℝ} (hy : 0<y) (hs : 0<s) (hc : 2*s≤y ∨ 2*y≤s) :
    (y⁻¹+|y-s|⁻¹)*min y s*|y-s|⁻¹≤6*y⁻¹*(min y s/max y s) := by
  let M := max y s
  let m := min y s
  let d := |y-s|
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have hm : 0<m := lt_min hy hs
  obtain ⟨hw,hd⟩ := scale hy hs hc
  have hdy : y/2≤d := (div_le_div_of_nonneg_right (le_max_left ..) (by norm_num : (0:ℝ)≤2)).trans hw
  have hi : d⁻¹≤2*y⁻¹ := by rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ hd hy];linarith
  have hratio : m*d⁻¹≤2*(m/M) := by rw [←div_eq_mul_inv,show 2*(m/M)=2*m/M by ring,div_le_div_iff₀ hd hM];nlinarith only [mul_le_mul_of_nonneg_left hw hm.le]
  change (y⁻¹+d⁻¹)*m*d⁻¹≤6*y⁻¹*(m/M)
  rw [mul_assoc]
  apply (mul_le_mul (show y⁻¹+d⁻¹≤3*y⁻¹ by linarith) hratio (by positivity) (by positivity)).trans_eq
  ring

end Input3ExteriorMove
