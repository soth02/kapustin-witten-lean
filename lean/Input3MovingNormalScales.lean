import Input3MovingHeights

open Set MeasureTheory Input3MovingHeights
set_option autoImplicit false
noncomputable section
namespace Input3MovingNormal

theorem half_power {y v e : ℝ} (hy : 0<y) (hv : y/2≤v) (he : 0≤e) (he1 : e≤1) :
    v^(-e) ≤ 2*y^(-e) := by
  have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0<y/2) hv (neg_nonpos.mpr he)
  have h2 : (2:ℝ)^e ≤ 2 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he1
  apply h.trans
  rw [Real.div_rpow hy.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hy.le (-e))]

theorem compare {y v Y s : ℝ} (hy : 0<y) (hs : 0<s)
    (hsmall : |Y-y|≤y/1024) (hd : 2*|Y-y| < |y-s|) (hv : v∈uIcc y Y) :
    (v⁻¹+|v-s|⁻¹)*min v s*|v-s|^(-(2/3):ℝ) ≤
    8*(y⁻¹+|y-s|⁻¹)*min y s*|y-s|^(-(2/3):ℝ) := by
  have hstep : |v-y|≤|Y-y| := by
    rcases le_total y Y with h|h
    · rw [uIcc_of_le h] at hv
      rw [abs_of_nonneg (sub_nonneg.mpr hv.1),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hv.2]
    · rw [uIcc_of_ge h] at hv
      rw [abs_of_nonpos (sub_nonpos.mpr hv.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hv.1]
  have hdiff := (abs_le.mp (hstep.trans hsmall))
  have ht : |y-s|≤|v-y|+|v-s| := by simpa only [abs_sub_comm y v] using abs_sub_le y v s
  have dn : 0 < |y-s| := by linarith [abs_nonneg (Y-y)]
  have dh : |y-s|/2 ≤ |v-s| := by linarith
  have hY : y/2 ≤ v := by linarith [hdiff.1]
  have hV : 0<v := by linarith
  have hD : 0 < |v-s| := by linarith
  have hmin : min v s ≤ 2*min y s := by
    rcases le_total y s with h|h
    · rw [min_eq_left h];linarith [min_le_left v s,hdiff.2]
    · rw [min_eq_right h];linarith [min_le_right v s]
  have hi : v⁻¹ ≤ 2*y⁻¹ := by rw [←one_div,←div_eq_mul_inv];apply (div_le_div_iff₀ hV hy).mpr;linarith
  have di : |v-s|⁻¹ ≤ 2*|y-s|⁻¹ := by rw [←one_div,←div_eq_mul_inv];apply (div_le_div_iff₀ hD dn).mpr;linarith
  have pow := half_power dn dh (by norm_num : (0:ℝ)≤2/3) (by norm_num)
  calc
    _ ≤ (2*y⁻¹+2*|y-s|⁻¹)*(2*min y s)*(2*|y-s|^(-(2/3):ℝ)) := by gcongr
    _ = _ := by ring

theorem divide_slice {y s δ : ℝ} (hy : 0<y) (hs : 0<s) (hδ : 0<δ) (hd : δ < |y-s|) :
    s⁻¹*((y⁻¹+|y-s|⁻¹)*min y s*|y-s|^(-(2/3):ℝ)) ≤ y⁻¹*value y s + tail y δ s := by
  have dpos := hδ.trans hd
  have hn := sub_ne_zero.mp (abs_pos.mp dpos)
  have H := mul_le_mul_of_nonneg_left (value_major hy hs hn) (inv_nonneg.mpr hy.le)
  have ratio : min y s/s ≤ 1 := (div_le_one hs).mpr (min_le_right ..)
  have hpow : 0 ≤ |y-s|⁻¹*|y-s|^(-(2/3):ℝ) := by positivity
  have R := mul_le_mul_of_nonneg_right ratio hpow
  rw [tail_eq hδ.le hd]
  have e : |y-s|^(-(5/3):ℝ)=|y-s|⁻¹*|y-s|^(-(2/3):ℝ) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add dpos];congr 1;norm_num
  rw [e]
  rw [div_eq_mul_inv] at H R
  nlinarith only [H,R]

theorem integrated_scale {y δ : ℝ} (hy : 0<y) (hδ : 0<δ) (hl : δ≤y) :
    δ*y^(-(1/3):ℝ)*(y⁻¹*(9*y^(1/3:ℝ))+3*δ^(-(2/3):ℝ)) ≤ 12*(δ/y)^(1/3:ℝ) := by
  have h : δ/y ≤ (δ/y)^(1/3:ℝ) := by
    nth_rw 1 [←Real.rpow_one (δ/y)]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hδ hy) ((div_le_one hy).mpr hl) (by norm_num)
  have e : δ*δ^(-(2/3):ℝ)=δ^(1/3:ℝ) := by
    nth_rw 1 [←Real.rpow_one δ];rw [←Real.rpow_add hδ];congr 1;norm_num
  rw [Real.div_rpow hδ.le hy.le] at h ⊢
  rw [Real.rpow_neg hy.le]
  have py := (Real.rpow_pos_of_pos hy (1/3:ℝ)).ne'
  calc
    _ = 9*(δ/y)+3*(δ*δ^(-(2/3):ℝ))/y^(1/3:ℝ) := by field_simp [py,hy.ne'];ring
    _ ≤ _ := by rw [e,mul_div_assoc];linarith

end Input3MovingNormal
