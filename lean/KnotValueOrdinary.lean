import KnotValueGeometry

set_option autoImplicit false
noncomputable section
namespace KWKnotValueOrdinary
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWKnotValue KWKnotValueGeometry

theorem planar_product (d : Data) (j : Fin 2) (p : Point) :
    boundaryModulus d (boundaryPoint p) =
      planarDistance d j (boundaryPoint p)*planarDistance d (Fin.rev j) (boundaryPoint p) := by
  rw [modulus_product]
  fin_cases j <;> simp [Fin.rev,mul_comm]

theorem ordinary_identity (d : Data) (j : Fin 2) (p : Point)
    (hy : 0 < p 3) (hown : 0 < planarDistance d j (boundaryPoint p))
    (hother : 0 < planarDistance d (Fin.rev j) (boundaryPoint p)) :
    reducedRemainder d j p = ordinaryRemainder d (boundaryPoint p) (p 3) -
      Real.log (distance d j p/planarDistance d j (boundaryPoint p)) := by
  have hR := hown.trans_le (own_factor_le_radius d j p)
  have hext : extendPoint (boundaryPoint p) (p 3) = p := by ext i; fin_cases i <;> rfl
  unfold ordinaryRemainder reducedRemainder
  rw [hext,planar_product d j p,
    Real.log_mul hy.ne' (mul_pos hown hother).ne',Real.log_mul hown.ne' hother.ne',
    Real.log_div hR.ne' hown.ne',Real.log_mul hy.ne' hR.ne']
  ring

theorem logarithm_ratio_bound (d : Data) (j : Fin 2) (p : Point)
    (hy : 0 ≤ p 3) (hown : 0 < planarDistance d j (boundaryPoint p)) :
    |Real.log (distance d j p/planarDistance d j (boundaryPoint p))| ≤
      p 3/planarDistance d j (boundaryPoint p) := by
  have hR := hown.trans_le (own_factor_le_radius d j p)
  have hlo : 1 ≤ distance d j p/planarDistance d j (boundaryPoint p) :=
    (le_div_iff₀ hown).mpr (by simpa using own_factor_le_radius d j p)
  have hs := distance_decomposition d j p
  have hup : distance d j p ≤ planarDistance d j (boundaryPoint p)+p 3 := by
    have hm := mul_nonneg hown.le hy
    nlinarith
  rw [abs_of_nonneg (Real.log_nonneg hlo)]
  refine (Real.log_le_sub_one_of_pos (div_pos hR hown)).trans ?_
  apply (sub_le_iff_le_add).mpr
  rw [←div_self hown.ne',←add_div]
  exact (div_le_div_iff_of_pos_right hown).mpr (by simpa [add_comm] using hup)

theorem sphere_planar_lower (d : Data) (j : Fin 2) (p : Point) (r : ℝ)
    (hr : 0 < r) (hR : distance d j p = r) (hy : 0 ≤ p 3) (hsmall : p 3 ≤ r/2) :
    r/2 ≤ planarDistance d j (boundaryPoint p) := by
  have hs := distance_decomposition d j p
  have hn : 0 ≤ planarDistance d j (boundaryPoint p) := Real.sqrt_nonneg _
  rw [hR] at hs
  nlinarith

theorem outer_linear_bound (d : Data) (ha : 0 < d.a) (hs : ScalarData d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : Fin 2, ∀ r : ℝ, 0 < r → r ≤ d.a/4 →
      ∀ p : Point, 0 < p 3 → distance d j p = r →
        |reducedRemainder d j p| ≤ B*(p 3)/r := by
  obtain ⟨cv,hcv,hcv4,C,hC,hval⟩ := KWScalarCollarValue.thin_value_clause d hs
    (3/2:ℝ) (by norm_num) (by norm_num)
  obtain ⟨K,hK,hcoarse⟩ := reduced_coarse_bound d ha hs.2.2.1
  let B : ℝ := C*2^(3/2:ℝ)+2+4*K/cv
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro j r hr hra p hy hR
  have hwindow : distance d j p ≤ d.a/4 := hR ▸ hra
  obtain ⟨_hRpos,hyR,haq,_hql,_hqu⟩ := knot_window_geometry d ha j p hy hwindow
  rw [hR] at hyR
  have hratio : 0 < p 3/r := div_pos hy hr
  have hratio1 : p 3/r ≤ 1 := (div_le_one hr).mpr hyR
  by_cases hthin : p 3 < cv*r/4
  · have hyhalf : p 3 ≤ r/2 := by
      have hm := mul_le_mul_of_nonneg_right hcv4 hr.le
      nlinarith
    have hown := sphere_planar_lower d j p r hr hR hy.le hyhalf
    have hownp : 0 < planarDistance d j (boundaryPoint p) := by linarith
    have hratio2 : p 3/planarDistance d j (boundaryPoint p) ≤ 2*(p 3/r) := by
      apply (div_le_iff₀ hownp).mpr
      apply (mul_le_mul_right hr).mp
      have he : (2*(p 3/r)*planarDistance d j (boundaryPoint p))*r =
          2*(p 3)*planarDistance d j (boundaryPoint p) := by field_simp
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left hown hy.le]
    have hordinary : p 3 < cv*rootDistance d (boundaryPoint p) := by
      rw [root_distance_near d ha j p hwindow]
      nlinarith [mul_le_mul_of_nonneg_left hown hcv.le]
    have hv := hval (boundaryPoint p) (p 3) hy hordinary
    rw [root_distance_near d ha j p hwindow] at hv
    have hlog := logarithm_ratio_bound d j p hy.le hownp
    rw [ordinary_identity d j p hy hownp (ha.trans_le haq)]
    have hpow : (p 3/planarDistance d j (boundaryPoint p))^(3/2:ℝ) ≤
        2^(3/2:ℝ)*(p 3/r) := by
      have hh := Real.rpow_le_rpow (div_pos hy hownp).le hratio2 (by norm_num : (0:ℝ) ≤ 3/2)
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hratio.le] at hh
      refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_self_of_le_one hratio.le hratio1 (by norm_num)
    have hv2 := hv.trans (mul_le_mul_of_nonneg_left hpow hC)
    have habs := abs_sub (ordinaryRemainder d (boundaryPoint p) (p 3))
      (Real.log (distance d j p/planarDistance d j (boundaryPoint p)))
    have hpositive : 0 ≤ (4*K/cv)*(p 3/r) := by positivity
    have he : B*(p 3)/r = (C*2^(3/2:ℝ)+2+4*K/cv)*(p 3/r) := by dsimp [B]; ring
    rw [he]
    nlinarith
  · have hsmall : cv*r/4 ≤ p 3 := le_of_not_gt hthin
    have hbase := hcoarse j p hy hwindow
    have hnear : K ≤ (4*K/cv)*(p 3/r) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hr).mpr
      have hm := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 4*K/cv by positivity)
      have he : (4*K/cv)*(cv*r/4) = K*r := by field_simp; ring
      simpa only [he] using hm
    have hBnear : 4*K/cv ≤ B := by
      have hh : 0 ≤ C*2^(3/2:ℝ) := by positivity
      dsimp [B]
      linarith
    exact hbase.trans (hnear.trans (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hBnear hratio.le))

end KWKnotValueOrdinary
