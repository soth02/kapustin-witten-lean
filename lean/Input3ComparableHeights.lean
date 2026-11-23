import Input3NearShells
import Input3SourceFubini
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace Input3ComparableHeights

noncomputable def side (y t : ℝ) := (Ioc 0 y).indicator (fun u : ℝ => u^(-(2/3):ℝ)) t
noncomputable def major (C y s : ℝ) := 2*C*y^(-(1/3):ℝ)*(side y (s-y)+side y (y-s))

theorem side_nonneg (y t : ℝ) : 0≤side y t :=
  indicator_nonneg (fun _ hu => Real.rpow_nonneg hu.1.le _) t

theorem major_nonneg {C y : ℝ} (hC : 0≤C) (hy : 0<y) (s : ℝ) : 0≤major C y s := by
  have h := add_nonneg (side_nonneg y (s-y)) (side_nonneg y (y-s)); unfold major; positivity

theorem mass {C y : ℝ} (hy : 0<y) : Integrable (major C y) ∧ (∫ s, major C y s)=12*C := by
  have hbase : (∫ t, side y t)=3*y^(1/3:ℝ) := by
    rw [show (fun t => side y t)=(Ioc 0 y).indicator (fun u : ℝ => u^(-(2/3):ℝ)) by rfl,integral_indicator measurableSet_Ioc,
      ←intervalIntegral.integral_of_le hy.le,integral_rpow (Or.inl (by norm_num))]
    norm_num; ring
  have hneg := integral_neg_eq_self (fun t : ℝ => side y (t+y)) volume
  have hplus : (∫ s, side y (s-y))=3*y^(1/3:ℝ) := by
    simpa only [sub_eq_add_neg] using (integral_add_right_eq_self (side y) (-y)).trans hbase
  have hminus : (∫ s, side y (y-s))=3*y^(1/3:ℝ) := by
    convert hneg.trans ((integral_add_right_eq_self (side y) y).trans hbase) using 2
    ring
  have hv := mul_pos (by norm_num : (0:ℝ)<3) (Real.rpow_pos_of_pos hy (1/3:ℝ))
  have hi := Integrable.of_integral_ne_zero (hplus.trans_ne hv.ne')
  have hj := Integrable.of_integral_ne_zero (hminus.trans_ne hv.ne')
  refine ⟨(hi.add hj).const_mul _,?_⟩
  unfold major
  rw [integral_const_mul,integral_add hi hj,hplus,hminus]
  have he : y^(-(1/3):ℝ)*y^(1/3:ℝ)=1 := by rw [←Real.rpow_add hy,neg_add_cancel,Real.rpow_zero]
  nlinarith only [congrArg (fun t : ℝ => (12*C)*t) he]

theorem dominates {C y s : ℝ} (hC : 0≤C) (hy : 0<y) (hs : 0<s) (hn : y≠s)
    (hc : max y s≤2*min y s) :
    s⁻¹*(C*y^(-(1/3):ℝ)*(max y s)*|y-s|^(-(2/3):ℝ))≤major C y s := by
  have hM : max y s≤2*s := hc.trans (mul_le_mul_of_nonneg_left (min_le_right y s) (by norm_num))
  have hD : |y-s|≤y := by
    have h' : s≤2*y := (le_max_right ..).trans (hc.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hsum : side y (s-y)+side y (y-s)=|y-s|^(-(2/3):ℝ) := by
    rcases lt_or_gt_of_ne hn with h|h
    · have he := abs_of_neg (sub_neg.mpr h)
      rw [he,neg_sub] at hD ⊢
      simp [side,indicator_of_mem (show s-y∈Ioc 0 y from ⟨by linarith,hD⟩),
        indicator_of_not_mem (show y-s∉Ioc 0 y from fun h' => by linarith [h'.1])]
    · rw [abs_of_pos (sub_pos.mpr h)] at hD ⊢
      simp [side,indicator_of_mem (show y-s∈Ioc 0 y from ⟨by linarith,hD⟩),
        indicator_of_not_mem (show s-y∉Ioc 0 y from fun h' => by linarith [h'.1])]
  rw [major,hsum]
  have hratio : s⁻¹*(max y s)≤2 := (inv_mul_le_iff₀ hs).mpr (by linarith only [hM])
  nlinarith only [mul_le_mul_of_nonneg_right hratio (show 0≤C*y^(-(1/3):ℝ)*|y-s|^(-(2/3):ℝ) by positivity)]

end Input3ComparableHeights
