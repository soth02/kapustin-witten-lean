import A3WeakDerivatives

noncomputable section
namespace KWA3HeightWeightDerivative
open KWTargetPerturbation KWTargetEnergy KWA3CoreIBP
open KWStaticKWDerivatives (slice coordDeriv)

theorem weight_hasDerivAt (nu y : ℝ) (hy : 0 < y) :
    HasDerivAt (weight nu) (nu / (y*(1+y)) * weight nu y) y := by
  have hd : HasDerivAt (fun z : ℝ => z/(1+z)) ((1+y-y)/(1+y)^2) y := by
    convert (hasDerivAt_id y).div ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y))
      (by linarith : 1+y ≠ 0) using 1
    simp
  have hr : 0 < y/(1+y) := div_pos hy (by linarith)
  have hh := hd.rpow_const (p := nu) (Or.inl (ne_of_gt hr))
  have he : ((1+y-y)/(1+y)^2)*nu*(y/(1+y))^(nu-1) =
      nu/(y*(1+y))*weight nu y := by
    rw [Real.rpow_sub hr,Real.rpow_one]
    unfold weight
    field_simp
    ring
  simpa only [he] using hh

/-- Only the height derivative changes under removal of the height weight. -/
theorem D_weight (nu : ℝ) (p : Point) (hp : p ∈ halfSpace) (i : Fin 4) :
    D (fun q => weight nu (q 3)) i p =
      if i=3 then nu/(p 3*(1+p 3))*weight nu (p 3) else 0 := by
  by_cases hi : i=3
  · subst i
    have hh := weight_hasDerivAt nu (p 3) hp
    have he : slice (fun q => weight nu (q 3)) p 3 = weight nu := by
      funext t
      simp [slice]
    change coordDeriv _ p 3 = _
    rw [coordDeriv,he,hh.deriv]
    simp
  · have he : slice (fun q => weight nu (q 3)) p i =
        fun _ => weight nu (p 3) := by
      funext t
      simp only [slice,Function.update_of_ne (Ne.symm hi)]
    change coordDeriv _ p i = _
    rw [coordDeriv,he,deriv_const]
    simp [hi]

/-- A nonzero-height fixture detects reversal of the unweighting derivative.
The multiplier is y/(1+y), so its actual height derivative at y=1 is 1/4. -/
theorem height_weight_derivative_fixture :
    D (fun q => weight 1 (q 3)) 3 (fun _ => (1 : ℝ)) = 1/4 := by
  rw [D_weight 1 (fun _ => 1) (by norm_num [halfSpace]) 3]
  norm_num [weight]

end KWA3HeightWeightDerivative
