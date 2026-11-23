import Input3EntireFarMoment

open MeasureTheory Set Filter
set_option autoImplicit false
noncomputable section
namespace Input3WeightedHeights

noncomputable def major (μ C y s : ℝ) :=
  (Ioc (0:ℝ) y).indicator (fun z => C*y^(-1-μ)*z^μ) s +
  (Ioi y).indicator (fun z => C*y^(1-μ)*z^(μ-2)) s

theorem nonnegative {μ C y : ℝ} (hC : 0≤C) (hy : 0<y) (s : ℝ) : 0 ≤ major μ C y s :=
  add_nonneg (indicator_nonneg (fun z hz => by have := hz.1; positivity) _)
    (indicator_nonneg (fun z hz => by have := hy.trans hz; positivity) _)

theorem integral {μ C y : ℝ} (hm : -1<μ) (hm' : μ<1) (hy : 0<y) :
    Integrable (major μ C y) ∧ ∫ s, major μ C y s = C/(1+μ)+C/(1-μ) := by
  have hm1 : 0 < μ+1 := by linarith
  have hml : 0 < 1-μ := by linarith
  have low : ∫ z in Ioc (0:ℝ) y, z^μ = y^(μ+1)/(μ+1) := by
    rw [←intervalIntegral.integral_of_le hy.le,integral_rpow (Or.inl hm),Real.zero_rpow hm1.ne',sub_zero]
  have hi : IntegrableOn (fun z : ℝ => z^μ) (Ioc 0 y) :=
    Integrable.of_integral_ne_zero (low.trans_ne (div_pos (Real.rpow_pos_of_pos hy _) hm1).ne')
  have upper := integral_Ioi_rpow_of_lt (by linarith : μ-2 < -1) hy
  have hj := integrableOn_Ioi_rpow_of_lt (by linarith : μ-2 < -1) hy
  have h1 := (integrable_indicator_iff measurableSet_Ioc).mpr (hi.const_mul (C*y^(-1-μ)))
  have h2 := (integrable_indicator_iff measurableSet_Ioi).mpr (hj.const_mul (C*y^(1-μ)))
  refine ⟨h1.add h2,?_⟩
  unfold major
  rw [integral_add h1 h2,integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    integral_const_mul,integral_const_mul,low,upper]
  have e1 : y^(-1-μ)*y^(μ+1)=1 := by rw [←Real.rpow_add hy]; convert Real.rpow_zero y using 2;ring
  have e2 : y^(1-μ)*y^(μ-2+1)=1 := by rw [←Real.rpow_add hy]; convert Real.rpow_zero y using 2;ring
  have ee : μ-2+1 = -(1-μ) := by ring
  rw [ee] at e2 ⊢
  rw [neg_div_neg_eq,add_comm μ 1]
  rw [add_comm μ 1] at e1
  calc
    _ = C/(1+μ)*(y^(-1-μ)*y^(1+μ))+C/(1-μ)*(y^(1-μ)*y^(-(1-μ))) := by ring
    _ = _ := by rw [e1,e2]; ring

theorem exact_weight {μ C y s : ℝ} (hy : 0<y) (hs : 0<s) :
    s⁻¹*((s/y)^μ*(C*(min y s/max y s))) = major μ C y s := by
  rw [Real.div_rpow hs.le hy.le]
  by_cases h : s≤y
  · rw [major,indicator_of_mem (show s∈Ioc (0:ℝ) y from ⟨hs,h⟩),indicator_of_not_mem (s:=Ioi y) (not_lt.mpr h : s∉Ioi y),add_zero,min_eq_right h,max_eq_left h]
    rw [show -1-μ = -(1+μ) by ring,Real.rpow_neg hy.le,Real.rpow_add hy,Real.rpow_one]
    field_simp [hy.ne',hs.ne',(Real.rpow_pos_of_pos hy μ).ne']; ring
  · have h' := lt_of_not_ge h
    rw [major,indicator_of_not_mem (show s∉Ioc (0:ℝ) y from fun w => h w.2),indicator_of_mem (show s∈Ioi y from h'),zero_add,min_eq_left h'.le,max_eq_right h'.le]
    rw [Real.rpow_sub hy,Real.rpow_one,Real.rpow_sub hs,show s^(2:ℝ)=s^2 from Real.rpow_natCast s 2]
    field_simp [hy.ne',hs.ne',(Real.rpow_pos_of_pos hy μ).ne']; ring

end Input3WeightedHeights
