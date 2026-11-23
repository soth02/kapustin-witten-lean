import FermiThinSourceBound

set_option autoImplicit false

/-! The actual normalized height weight on the thin profile can be dominated
by a purely radial power. This uses the stronger beta ≥ 1 + epsilon range,
which is implied by the intended scalar residual input. -/
noncomputable section
namespace KWTargetFermiThinRadialBound
open KWTargetEnergy KWTargetApproximation KWTargetOrdinaryBound
open KWTargetFermiResidualProfile KWTargetFermiThinCoreBounds
open KWTargetScalarResidualInput

/-- A height/radius monomial after applying the literal target weight. -/
theorem weighted_monomial_bound (epsilon k y r H : ℝ)
    (he : 0≤epsilon) (hk : epsilon≤k) (hy : 0<y)
    (hyr : y≤r) (hyH : y≤H) :
    (weight epsilon y)⁻¹*(y^k/r^(k+1))≤
      (1+H)^epsilon*r^(-1-epsilon) := by
  have hr : 0<r := hy.trans_le hyr
  have h1 : 0<1+y := by linarith
  have hpow : (y/r)^(k-epsilon)≤1 :=
    Real.rpow_le_one (div_nonneg hy.le hr.le) ((div_le_one hr).mpr hyr) (sub_nonneg.mpr hk)
  have hu : (1+y)^epsilon≤(1+H)^epsilon :=
    Real.rpow_le_rpow h1.le (by linarith) he
  have hi : (weight epsilon y)⁻¹*(y^k/r^(k+1)) =
      (1+y)^epsilon*(y/r)^(k-epsilon)*r^(-1-epsilon) := by
    have hex : -1-epsilon = -(epsilon+1) := by ring
    rw [weight,Real.div_rpow hy.le h1.le,inv_div,Real.div_rpow hy.le hr.le,
      Real.rpow_sub hy,Real.rpow_sub hr,hex,Real.rpow_neg hr.le,
      Real.rpow_add_one hr.ne',Real.rpow_add_one hr.ne']
    field_simp
    ring
  rw [hi]
  have ha : (1+y)^epsilon*(y/r)^(k-epsilon)≤(1+H)^epsilon := by
    calc
      _ ≤ (1+y)^epsilon*1 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg h1.le _)
      _ ≤ _ := by simpa using hu
  exact mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hr.le _)

/-- Both summands of the actual thin majorant have one common radial bound. -/
theorem weighted_thin_majorant (epsilon beta y r H : ℝ)
    (he : 0≤epsilon) (he1 : epsilon≤1) (hb : 1+epsilon≤beta)
    (hy : 0<y) (hyr : y≤r) (hyH : y≤H) :
    (weight epsilon y)⁻¹*(y/r^2+y^(beta-1)/r^beta)≤
      2*(1+H)^epsilon*r^(-1-epsilon) := by
  have hfirst := weighted_monomial_bound epsilon 1 y r H he he1 hy hyr hyH
  have hsecond := weighted_monomial_bound epsilon (beta-1) y r H he (by linarith) hy hyr hyH
  norm_num only [Real.rpow_one,show (1:ℝ)+1=2 by norm_num,Real.rpow_two] at hfirst
  rw [show beta-1+1=beta by ring] at hsecond
  rw [mul_add]
  linarith

/-- The actual profile, with its scalar hypotheses exposed, is bounded in
weighted components by the inverse planar radius to power 1 + epsilon. -/
theorem thin_weighted_profile_bound (d : Data) (epsilon beta H : ℝ)
    (he : 0≤epsilon) (he1 : epsilon≤1) (hb : 1+epsilon≤beta)
    (hThin : ThinScalarJets d beta) :
    ∃c:ℝ, 0<c ∧ c≤1/4 ∧ ∃K:ℝ, 0≤K ∧
      ∀q:BoundaryPoint, ∀y:ℝ, 0<y → y≤H → y<c*rootDistance d q →
      ∀row:Fin 7, ∀a:Fin 3,
      |(weight epsilon y)⁻¹*profile d (extendPoint q y) row a|≤
        2*K*(1+H)^epsilon*(rootDistance d q)^(-1-epsilon) := by
  obtain ⟨c,hc,hc1,K,hK,hprofile⟩ := thin_profile_bound d beta (by linarith) hThin
  refine ⟨c,hc,hc1,K,hK,?_⟩
  intro q y hy hyH hthin row a
  have hr : 0<rootDistance d q := (mul_pos_iff.mp (hy.trans hthin)).resolve_right (by intro h; linarith [h.1]) |>.2
  have hyr : y≤rootDistance d q := by nlinarith
  have hw : 0≤(weight epsilon y)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  rw [abs_mul,abs_of_nonneg hw]
  calc
    _ ≤ (weight epsilon y)⁻¹*(K*(y/(rootDistance d q)^2+y^(beta-1)/(rootDistance d q)^beta)) :=
      mul_le_mul_of_nonneg_left (hprofile q y hy hthin row a) hw
    _ = K*((weight epsilon y)⁻¹*(y/(rootDistance d q)^2+y^(beta-1)/(rootDistance d q)^beta)) := by ring
    _ ≤ K*(2*(1+H)^epsilon*(rootDistance d q)^(-1-epsilon)) :=
      mul_le_mul_of_nonneg_left (weighted_thin_majorant epsilon beta y _ H he he1 hb hy hyr hyH) hK
    _ = _ := by ring

end KWTargetFermiThinRadialBound
