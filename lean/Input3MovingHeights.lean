import Input3ComparableHeights
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace Input3MovingHeights

noncomputable def near (y d s : ℝ) := Input3ComparableHeights.side d (s-y)+Input3ComparableHeights.side d (y-s)
noncomputable def tailSide (d t : ℝ) := (Ioi d).indicator (fun u : ℝ => u^(-(5/3):ℝ)) t
noncomputable def tail (y d s : ℝ) := tailSide d (s-y)+tailSide d (y-s)
noncomputable def value (y s : ℝ) := near y y s+y*tail y y s

theorem near_nn (y d s : ℝ) : 0≤near y d s := add_nonneg (Input3ComparableHeights.side_nonneg ..) (Input3ComparableHeights.side_nonneg ..)
theorem tailSide_nn {d : ℝ} (hd : 0≤d) (t : ℝ) : 0≤tailSide d t :=
  indicator_nonneg (fun _ hu => Real.rpow_nonneg (le_trans hd (le_of_lt hu)) _) t
theorem tail_nn (y : ℝ) {d : ℝ} (hd : 0≤d) (s : ℝ) : 0≤tail y d s := add_nonneg (tailSide_nn hd _) (tailSide_nn hd _)
theorem value_nn {y : ℝ} (hy : 0≤y) (s : ℝ) : 0≤value y s := add_nonneg (near_nn ..) (mul_nonneg hy (tail_nn _ hy _))

private theorem bilateral (f : ℝ → ℝ) {A : ℝ} (hA : 0<A) (h : ∫ t, f t=A) (y : ℝ) :
    Integrable (fun s => f (s-y)+f (y-s)) ∧ (∫ s,f (s-y)+f (y-s))=2*A := by
  have hp : (∫ s,f (s-y))=A := by simpa only [sub_eq_add_neg] using (integral_add_right_eq_self f (-y)).trans h
  have hn : (∫ s,f (y-s))=A := by
    convert (integral_neg_eq_self (fun t : ℝ => f (t+y)) volume).trans ((integral_add_right_eq_self f y).trans h) using 2
    ring
  have hi := Integrable.of_integral_ne_zero (hp.trans_ne hA.ne')
  have hj := Integrable.of_integral_ne_zero (hn.trans_ne hA.ne')
  exact ⟨hi.add hj,by rw [integral_add hi hj,hp,hn];ring⟩

theorem near_mass (y : ℝ) {d : ℝ} (hd : 0<d) :
    Integrable (near y d) ∧ (∫ s,near y d s)=6*d^(1/3:ℝ) := by
  have hh : (∫ t, Input3ComparableHeights.side d t)=3*d^(1/3:ℝ) := by
    rw [show (fun t => Input3ComparableHeights.side d t)=(Ioc 0 d).indicator (fun u : ℝ => u^(-(2/3):ℝ)) by rfl,
      integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le hd.le,integral_rpow (Or.inl (by norm_num))]
    norm_num;ring
  obtain ⟨hi,h⟩ := bilateral _ (by positivity : 0<3*d^(1/3:ℝ)) hh y
  exact ⟨hi,h.trans (by ring)⟩

theorem tail_mass (y : ℝ) {d : ℝ} (hd : 0<d) :
    Integrable (tail y d) ∧ (∫ s,tail y d s)=3*d^(-(2/3):ℝ) := by
  have hh : (∫ t,tailSide d t)=(3/2:ℝ)*d^(-(2/3):ℝ) := by
    rw [show (fun t => tailSide d t)=(Ioi d).indicator (fun u : ℝ => u^(-(5/3):ℝ)) by rfl, integral_indicator measurableSet_Ioi,
      integral_Ioi_rpow_of_lt (by norm_num) hd]
    norm_num;ring
  obtain ⟨hi,h⟩ := bilateral _ (by positivity : 0<(3/2:ℝ)*d^(-(2/3):ℝ)) hh y
  exact ⟨hi,h.trans (by ring)⟩

theorem near_eq {y d s : ℝ} (hn : y≠s) (h : |y-s|≤d) : near y d s=|y-s|^(-(2/3):ℝ) := by
  rcases lt_or_gt_of_ne hn with hys|hys
  · rw [abs_of_neg (sub_neg.mpr hys),neg_sub] at h ⊢
    simp [near,Input3ComparableHeights.side,indicator_of_mem (show s-y∈Ioc 0 d from ⟨by linarith,h⟩),
      indicator_of_not_mem (show y-s∉Ioc 0 d from fun h' => by linarith [h'.1])]
  · rw [abs_of_pos (sub_pos.mpr hys)] at h ⊢
    simp [near,Input3ComparableHeights.side,indicator_of_mem (show y-s∈Ioc 0 d from ⟨by linarith,h⟩),
      indicator_of_not_mem (show s-y∉Ioc 0 d from fun h' => by linarith [h'.1])]

theorem tail_eq {y d s : ℝ} (hd : 0≤d) (h : d < |y-s|) : tail y d s=|y-s|^(-(5/3):ℝ) := by
  rcases le_total y s with hys|hys
  · rw [abs_of_nonpos (sub_nonpos.mpr hys),neg_sub] at h ⊢
    simp [tail,tailSide,indicator_of_mem (show s-y∈Ioi d from h),
      indicator_of_not_mem (show y-s∉Ioi d from not_lt.mpr (by linarith))]
    intro bad; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hys)] at h ⊢
    simp [tail,tailSide,indicator_of_mem (show y-s∈Ioi d from h),
      indicator_of_not_mem (show s-y∉Ioi d from not_lt.mpr (by linarith))]
    intro bad; linarith

theorem value_mass {y : ℝ} (hy : 0<y) : Integrable (value y) ∧ (∫ s,value y s)=9*y^(1/3:ℝ) := by
  obtain ⟨hi,H⟩ := near_mass y hy
  obtain ⟨hj,J⟩ := tail_mass y hy
  refine ⟨hi.add (hj.const_mul y),?_⟩
  unfold value
  rw [integral_add hi (hj.const_mul y),integral_const_mul,H,J]
  have e : y*y^(-(2/3):ℝ)=y^(1/3:ℝ) := by nth_rw 1 [←Real.rpow_one y];rw [←Real.rpow_add hy];congr 1;norm_num
  linarith only [e]

theorem value_major {y s : ℝ} (hy : 0<y) (hs : 0<s) (hn : y≠s) :
    (min y s/s)*|y-s|^(-(2/3):ℝ)≤value y s := by
  let d := |y-s|
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hpow : 0≤d^(-(2/3):ℝ) := (Real.rpow_pos_of_pos hd _).le
  have hratio : min y s/s≤1 := (div_le_one hs).2 (min_le_right ..)
  by_cases h : d≤y
  · rw [value,near_eq hn h]
    exact (mul_le_of_le_one_left hpow hratio).trans (le_add_of_nonneg_right (mul_nonneg hy.le (tail_nn _ hy.le _)))
  · have hd' : y<d := lt_of_not_ge h
    have hys : y≤s := by by_contra! he; have he' : d=y-s := abs_of_pos (sub_pos.mpr he);linarith
    have hds : d≤s := by dsimp only [d];rw [abs_of_nonpos (sub_nonpos.mpr hys)];linarith
    have hr : min y s/s≤y/d := by rw [min_eq_left hys];exact div_le_div_of_nonneg_left hy.le hd hds
    have e : d⁻¹*d^(-(2/3):ℝ)=d^(-(5/3):ℝ) := by rw [←Real.rpow_neg_one,←Real.rpow_add hd];congr 1;norm_num
    rw [value,tail_eq hy.le hd']
    apply (mul_le_mul_of_nonneg_right hr hpow).trans
    change y/d*d^(-(2/3):ℝ)≤near y y s+y*d^(-(5/3):ℝ)
    rw [div_eq_mul_inv,mul_assoc,e]
    exact le_add_of_nonneg_left (near_nn ..)

end Input3MovingHeights
