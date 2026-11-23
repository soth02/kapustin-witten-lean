import FermiThinRadialBound
import FermiCoreRadius

set_option autoImplicit false
noncomputable section
namespace KWTargetWeightedCoreRadialBound
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWTargetOrdinaryBound
open KWTargetFermiResidualProfile KWTargetFermiThinRadialBound
open KWTargetScalarResidualInput KWTargetFermiCoreGeometry KWTargetFermiCoreRadius

/-- Transfer an inverse power through an actual one-sided radius comparison. -/
theorem inverse_power_bound (r R A k : ℝ) (hr : 0<r) (hR : 0<R)
    (hA : 0<A) (hk : 0≤k) (h : R≤A*r) :
    r^(-k)≤A^k*R^(-k) := by
  have hp := Real.rpow_le_rpow hR.le h hk
  rw [Real.mul_rpow hA.le hr.le] at hp
  rw [Real.rpow_neg hr.le,Real.rpow_neg hR.le]
  simpa only [one_div,div_eq_mul_inv,one_mul] using
    (div_le_div_iff₀ (Real.rpow_pos_of_pos hr k) (Real.rpow_pos_of_pos hR k)).mpr
      (show 1*R^k≤A^k*r^k by simpa using hp)

/-- The two-term thin bound controls the actual weighted profile by a purely
three-dimensional radial singularity in each labelled core. -/
theorem thin_core_weighted_radial (d : Data) (hd : ValidData d) (epsilon beta H : ℝ)
    (he : 0≤epsilon) (he1 : epsilon≤1) (hb : 1+epsilon≤beta) (hH : 0≤H)
    (hThin : ThinScalarJets d beta) :
    ∃c:ℝ, 0<c ∧ c≤1/4 ∧ ∃K:ℝ, 0≤K ∧
      ∀j:Fin 2, ∀p:Point, 0<p 3 → p 3≤H → boundaryPoint p∈core d j →
      p 3<c*rootDistance d (boundaryPoint p) →
      ∀row:Fin 7, ∀a:Fin 3,
      |(weight epsilon (p 3))⁻¹*profile d p row a|≤
        K*(distance d j p)^(-1-epsilon) := by
  obtain ⟨c,hc,hc1,K,hK,hprofile⟩ := thin_weighted_profile_bound d epsilon beta H he he1 hb hThin
  refine ⟨c,hc,hc1,2*K*(1+H)^epsilon*2^(1+epsilon),?_,?_⟩
  · positivity
  intro j p hp hpH hcore hthin row a
  have hr : 0<rootDistance d (boundaryPoint p) := by nlinarith
  have hthin' : p 3≤rootDistance d (boundaryPoint p) := by nlinarith
  have hR : 0<distance d j p := Real.sqrt_pos.mpr (by positivity)
  have hbnd := thin_radius_bound d hd j p hp hcore hthin'
  have hpower := inverse_power_bound _ _ 2 (1+epsilon) hr hR (by norm_num) (by linarith) hbnd
  rw [show -(1+epsilon)= -1-epsilon by ring] at hpower
  have hactual := hprofile (boundaryPoint p) (p 3) hp hpH hthin row a
  have hext : extendPoint (boundaryPoint p) (p 3)=p := by ext i; fin_cases i <;> rfl
  rw [hext] at hactual
  calc
    _ ≤ 2*K*(1+H)^epsilon*(rootDistance d (boundaryPoint p))^(-1-epsilon) := hactual
    _ ≤ 2*K*(1+H)^epsilon*(2^(1+epsilon)*(distance d j p)^(-1-epsilon)) :=
      mul_le_mul_of_nonneg_left hpower (by positivity)
    _ = _ := by ring

/-- In a north cone, an unweighted C/R component bound and the real height
weight give the same inverse radial power as on the thin side. -/
theorem north_weighted_bound (epsilon y R H A C f : ℝ)
    (he : 0≤epsilon) (hy : 0<y) (hR : 0<R) (hA : 0<A) (hC : 0≤C)
    (hyH : y≤H) (hnorth : R≤A*y) (hf : |f|≤C/R) :
    |(weight epsilon y)⁻¹*f|≤C*(1+H)^epsilon*A^epsilon*R^(-1-epsilon) := by
  have h1 : 0<1+y := by linarith
  have hH : 0<1+H := by linarith
  have hypow : 0≤y^(-epsilon) := Real.rpow_nonneg hy.le _
  have hRpow : 0≤R^(-epsilon) := Real.rpow_nonneg hR.le _
  have hw : (weight epsilon y)⁻¹=(1+y)^epsilon*y^(-epsilon) := by
    rw [weight,Real.div_rpow hy.le h1.le,inv_div,Real.rpow_neg hy.le,div_eq_mul_inv]
  have hu := Real.rpow_le_rpow h1.le (show 1+y≤1+H by linarith) he
  have hp := inverse_power_bound y R A epsilon hy hR hA he hnorth
  rw [abs_mul,hw,abs_of_nonneg (by positivity : 0≤(1+y)^epsilon*y^(-epsilon))]
  calc
    _ ≤ ((1+H)^epsilon*(A^epsilon*R^(-epsilon)))*(C/R) :=
      mul_le_mul (mul_le_mul hu hp (by positivity) (by positivity)) hf (abs_nonneg _) (by positivity)
    _ = C*(1+H)^epsilon*A^epsilon*R^(-1-epsilon) := by
      rw [show -1-epsilon= -epsilon-1 by ring,Real.rpow_sub_one hR.ne']
      ring

end KWTargetWeightedCoreRadialBound
