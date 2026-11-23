import Input2PolarTensorCore946
set_option autoImplicit false
open Set KWSzaHtail258 KWSeamm280
open scoped ContDiff
noncomputable section
namespace Input2PolarTensorDerivative957
open Input2PolarTensorCore946

theorem sphere3_sum_sq (omega : Sphere3) :
    ((omega : Euc3) 0) ^ 2 + ((omega : Euc3) 1) ^ 2 + ((omega : Euc3) 2) ^ 2 = 1 := by
  have hmem : (omega : Euc3) ∈ Metric.sphere (0 : Euc3) 1 := omega.property
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at hmem
  change ∑ i : Fin 3, ((omega : Euc3) i) ^ 2 = 1 ^ 2 at hmem
  rw [Fin.sum_univ_three] at hmem
  linarith

theorem polarMap_sub_center (c R : ℝ) (omega : Sphere3) (j : Fin 3) :
    polarMap c (R, omega) j - center c j = R * (omega : Euc3) j := by
  change (center c j + R * (omega : Euc3) j) - center c j = R * (omega : Euc3) j
  ring

theorem sqRadius_eq_sum_sub_center (c : ℝ) (x : X3) :
    sqRadius c x =
      (x 0 - center c 0) ^ 2 + (x 1 - center c 1) ^ 2 + (x 2 - center c 2) ^ 2 := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  unfold sqRadius Input2PolarTensorCore946.center
  simp [h10, h20]

theorem sqRadius_polarMap (c R : ℝ) (omega : Sphere3) :
    sqRadius c (polarMap c (R, omega)) = R ^ 2 := by
  rw [sqRadius_eq_sum_sub_center,
    polarMap_sub_center c R omega 0,
    polarMap_sub_center c R omega 1,
    polarMap_sub_center c R omega 2]
  have hsph := sphere3_sum_sq omega
  calc
    (R * (omega : Euc3) 0) ^ 2 + (R * (omega : Euc3) 1) ^ 2 + (R * (omega : Euc3) 2) ^ 2
      = R ^ 2 * (((omega : Euc3) 0) ^ 2 + ((omega : Euc3) 1) ^ 2 + ((omega : Euc3) 2) ^ 2) := by ring
    _ = R ^ 2 * 1 := by rw [hsph]
    _ = R ^ 2 := by ring

theorem radius_polarMap (c R : ℝ) (hR : 0 < R) (omega : Sphere3) :
    radius c (polarMap c (R, omega)) = R := by
  change Real.sqrt (sqRadius c (polarMap c (R, omega))) = R
  rw [sqRadius_polarMap]
  exact Real.sqrt_sq (le_of_lt hR)

theorem polarMap_ne_center (c R : ℝ) (hR : 0 < R) (omega : Sphere3) :
    polarMap c (R, omega) ≠ center c := by
  intro h
  have hrad := congrArg (radius c) h
  rw [radius_polarMap c R hR omega, radius_center] at hrad
  linarith

theorem direction_polarMap (c R : ℝ) (hR : 0 < R) (omega : Sphere3) :
    direction c (polarMap c (R, omega)) = (omega : Euc3) := by
  ext j
  change (polarMap c (R, omega) j - center c j) / radius c (polarMap c (R, omega)) = (omega : Euc3) j
  rw [polarMap_sub_center, radius_polarMap c R hR omega]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  field_simp [hR_ne]

theorem hasFDerivAt_coord_sub_center_sq (c : ℝ) (x : X3) (j : Fin 3) :
    HasFDerivAt (fun y : X3 => (y j - center c j) ^ 2)
      ((2 * (x j - center c j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x := by
  have hsub : HasFDerivAt (fun y : X3 => y j - center c j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x :=
    (hasFDerivAt_apply j x).sub_const (center c j)
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (x j - center c j)) (x j - center c j) := by
    simpa using hasDerivAt_pow 2 (x j - center c j)
  refine (hpow.comp_hasFDerivAt x hsub).congr_fderiv ?_
  ext v
  simp [mul_comm]

noncomputable def sqRadiusFDeriv (c : ℝ) (x : X3) : X3 →L[ℝ] ℝ :=
  ((2 * (x 0 - center c 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0 +
    (2 * (x 1 - center c 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) +
    (2 * (x 2 - center c 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

theorem hasFDerivAt_sqRadius (c : ℝ) (x : X3) :
    HasFDerivAt (sqRadius c) (sqRadiusFDeriv c x) x := by
  have hfun : sqRadius c = fun y : X3 =>
      ((y 0 - center c 0) ^ 2 + (y 1 - center c 1) ^ 2) + (y 2 - center c 2) ^ 2 := by
    funext y
    exact sqRadius_eq_sum_sub_center c y
  rw [hfun]
  exact ((hasFDerivAt_coord_sub_center_sq c x 0).add
    (hasFDerivAt_coord_sub_center_sq c x 1)).add
    (hasFDerivAt_coord_sub_center_sq c x 2)

theorem sqRadiusFDeriv_apply_single (c : ℝ) (x : X3) (j : Fin 3) :
    sqRadiusFDeriv c x (Pi.single j 1) = 2 * (x j - center c j) := by
  unfold sqRadiusFDeriv
  fin_cases j <;> simp

noncomputable def radiusFDeriv (c : ℝ) (x : X3) : X3 →L[ℝ] ℝ :=
  (1 / (2 * radius c x)) • sqRadiusFDeriv c x

theorem hasFDerivAt_radius_of_ne_center {c : ℝ} {x : X3} (hx : x ≠ center c) :
    HasFDerivAt (radius c) (radiusFDeriv c x) x := by
  change HasFDerivAt (fun y : X3 => Real.sqrt (sqRadius c y))
    ((1 / (2 * Real.sqrt (sqRadius c x))) • sqRadiusFDeriv c x) x
  exact (hasFDerivAt_sqRadius c x).sqrt (ne_of_gt (sqRadius_pos_of_ne_center hx))

theorem radiusFDeriv_apply_single {c : ℝ} {x : X3} (hx : x ≠ center c) (j : Fin 3) :
    radiusFDeriv c x (Pi.single j 1) = (x j - center c j) / radius c x := by
  unfold radiusFDeriv
  rw [ContinuousLinearMap.smul_apply, sqRadiusFDeriv_apply_single, smul_eq_mul]
  have hrad : radius c x ≠ 0 := radius_ne_zero_of_ne_center hx
  field_simp [hrad]
  ring

theorem radiusFDeriv_polarMap_apply_single (c R : ℝ) (hR : 0 < R) (omega : Sphere3) (j : Fin 3) :
    radiusFDeriv c (polarMap c (R, omega)) (Pi.single j 1) = (omega : Euc3) j := by
  rw [radiusFDeriv_apply_single (polarMap_ne_center c R hR omega) j,
    polarMap_sub_center, radius_polarMap c R hR omega]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  field_simp [hR_ne]

noncomputable def directionCoordFDeriv (c : ℝ) (x : X3) (i : Fin 3) : X3 →L[ℝ] ℝ :=
  (x i - center c i) • ((-(radius c x ^ 2)⁻¹) • radiusFDeriv c x) +
    (radius c x)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

theorem hasFDerivAt_directionCoord_of_ne_center {c : ℝ} {x : X3} (hx : x ≠ center c) (i : Fin 3) :
    HasFDerivAt (fun y : X3 => (y i - center c i) / radius c y)
      (directionCoordFDeriv c x i) x := by
  have hfun : (fun y : X3 => (y i - center c i) / radius c y) =
      fun y : X3 => (y i - center c i) * (radius c y)⁻¹ := by
    funext y
    exact div_eq_mul_inv _ _
  rw [hfun]
  have hsub : HasFDerivAt (fun y : X3 => y i - center c i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x :=
    (hasFDerivAt_apply i x).sub_const (center c i)
  have hinv : HasFDerivAt (fun y : X3 => (radius c y)⁻¹)
      ((-(radius c x ^ 2)⁻¹) • radiusFDeriv c x) x :=
    (hasDerivAt_inv (radius_ne_zero_of_ne_center hx)).comp_hasFDerivAt x
      (hasFDerivAt_radius_of_ne_center hx)
  exact hsub.mul hinv

noncomputable def directionFDeriv (c : ℝ) (x : X3) : X3 →L[ℝ] Euc3 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (directionCoordFDeriv c x))

theorem hasFDerivAt_direction_of_ne_center {c : ℝ} {x : X3} (hx : x ≠ center c) :
    HasFDerivAt (direction c) (directionFDeriv c x) x := by
  have hpi : HasFDerivAt (fun y : X3 => fun i : Fin 3 => (y i - center c i) / radius c y)
      (ContinuousLinearMap.pi (directionCoordFDeriv c x)) x :=
    hasFDerivAt_pi.mpr (hasFDerivAt_directionCoord_of_ne_center hx)
  exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).hasFDerivAt).comp
    x hpi

theorem directionFDeriv_polarMap_apply_single (c R : ℝ) (hR : 0 < R) (omega : Sphere3) (j : Fin 3) :
    directionFDeriv c (polarMap c (R, omega)) (Pi.single j 1) =
      R⁻¹ • (((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
        ((omega : Euc3) j) • (omega : Euc3)) := by
  ext i
  change directionCoordFDeriv c (polarMap c (R, omega)) i (Pi.single j 1) =
    R⁻¹ * ((Pi.single j 1 : X3) i - (omega : Euc3) j * (omega : Euc3) i)
  unfold directionCoordFDeriv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [polarMap_sub_center, radius_polarMap c R hR omega,
    radiusFDeriv_polarMap_apply_single c R hR omega j]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  field_simp [hR_ne]
  ring

theorem hasDerivAt_phi_div_ofReal
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ => phi t / (t : ℂ))
      (deriv phi r / (r : ℂ) - phi r / (r : ℂ) ^ 2) r := by
  have hphi_d : HasDerivAt phi (deriv phi r) r :=
    (hphi.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hofReal_d : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 r := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  refine (hphi_d.div hofReal_d hrC).congr_deriv ?_
  field_simp [hrC]
  ring

theorem hasFDerivAt_scalarFactor_of_ne_center (c : ℝ)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi) {x : X3} (hx : x ≠ center c) :
    HasFDerivAt (fun y : X3 => phi (radius c y) / (radius c y : ℂ))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv phi (radius c x) / (radius c x : ℂ) - phi (radius c x) / (radius c x : ℂ) ^ 2)).comp
        (radiusFDeriv c x)) x := by
  have h1 : HasFDerivAt (fun t : ℝ => phi t / (t : ℂ))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv phi (radius c x) / (radius c x : ℂ) - phi (radius c x) / (radius c x : ℂ) ^ 2))
      (radius c x) :=
    (hasDerivAt_phi_div_ofReal phi hphi (radius_ne_zero_of_ne_center hx)).hasFDerivAt
  exact h1.comp x (hasFDerivAt_radius_of_ne_center hx)

noncomputable def rawTensorFDeriv (c : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ) (x : X3) :
    X3 →L[ℝ] Cflat :=
  (phi (radius c x) / (radius c x : ℂ)) •
      ((fderiv ℝ a (direction c x)).comp (directionFDeriv c x)) +
    (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv phi (radius c x) / (radius c x : ℂ) - phi (radius c x) / (radius c x : ℂ) ^ 2)).comp
        (radiusFDeriv c x)).smulRight (a (direction c x)))

theorem hasFDerivAt_rawTensor_of_ne_center (c : ℝ)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    {x : X3} (hx : x ≠ center c) :
    HasFDerivAt (rawTensor c a phi) (rawTensorFDeriv c a phi x) x := by
  have ha_diff : Differentiable ℝ a := (contDiff_infty_iff_fderiv.mp ha).1
  have ha_dir : HasFDerivAt (fun y : X3 => a (direction c y))
      ((fderiv ℝ a (direction c x)).comp (directionFDeriv c x)) x :=
    (ha_diff (direction c x)).hasFDerivAt.comp x (hasFDerivAt_direction_of_ne_center hx)
  exact (hasFDerivAt_scalarFactor_of_ne_center c phi hphi hx).smul ha_dir

theorem hasFDerivAt_tensor_of_ne_center (c : ℝ)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    {x : X3} (hx : x ≠ center c) :
    HasFDerivAt (tensor c a phi) (rawTensorFDeriv c a phi x) x := by
  have hev : tensor c a phi =ᶠ[nhds x] rawTensor c a phi := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact if_neg hy
  exact (hasFDerivAt_rawTensor_of_ne_center c a ha phi hphi hx).congr_of_eventuallyEq hev

theorem tensor_coordinate_derivative
    (c : ℝ) (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (R : ℝ) (hR : 0 < R) (omega : Sphere3) (j : Fin 3) :
    fderiv ℝ (tensor c a phi) (polarMap c (R, omega)) (Pi.single j 1) =
      (((deriv phi R / (R : ℂ) - phi R / (R : ℂ)^2) *
          (((omega : Euc3) j) : ℂ)) • a (omega : Euc3)) +
      (phi R / (R : ℂ)^2) •
        (fderiv ℝ a (omega : Euc3)
          (((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
            ((omega : Euc3) j) • (omega : Euc3))) := by
  have hx : polarMap c (R, omega) ≠ center c := polarMap_ne_center c R hR omega
  have hf := (hasFDerivAt_tensor_of_ne_center c a ha phi hphi hx).fderiv
  rw [hf]
  unfold rawTensorFDeriv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply]
  rw [radius_polarMap c R hR omega, direction_polarMap c R hR omega,
    radiusFDeriv_polarMap_apply_single c R hR omega j,
    directionFDeriv_polarMap_apply_single c R hR omega j]
  rw [ContinuousLinearMap.map_smul]
  have hscalar1 :
      ((omega : Euc3) j) • (deriv phi R / (R : ℂ) - phi R / (R : ℂ) ^ 2) =
        (deriv phi R / (R : ℂ) - phi R / (R : ℂ) ^ 2) * (((omega : Euc3) j) : ℂ) := by
    rw [Complex.real_smul, mul_comm]
  let v : Euc3 :=
    ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
      ((omega : Euc3) j) • (omega : Euc3)
  have hscalar2 :
      (phi R / (R : ℂ)) • (R⁻¹ • fderiv ℝ a (omega : Euc3) v) =
        (phi R / (R : ℂ) ^ 2) • fderiv ℝ a (omega : Euc3) v := by
    have hRinv : R⁻¹ • fderiv ℝ a (omega : Euc3) v =
        ((R⁻¹ : ℝ) : ℂ) • fderiv ℝ a (omega : Euc3) v := by
      ext k
      simp [Complex.real_smul]
    rw [hRinv, smul_smul]
    congr 1
    push_cast
    ring
  rw [hscalar1, hscalar2, add_comm]

end Input2PolarTensorDerivative957
