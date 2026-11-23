import Input2PolarTensorCore946
set_option autoImplicit false
open Set KWSzaHtail258 KWSeamm280
open scoped ContDiff ENNReal
noncomputable section
namespace Input2PolarTensorCore946

/-- Canonical `testSpace` packaging of `packedTensor c a phi` under the hypotheses of
`polar_tensor_test603`. -/
noncomputable def polarTensorTestSpace (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hphi_cpt : HasCompactSupport phi)
    (hR : tsupport phi ⊆ Ioo 0 rho)
    (hOmega : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)}) :
    KWHx612.testSpace :=
  ⟨packedTensor c a phi,
    polar_tensor_test603 c rho hrho a ha phi hphi hphi_cpt hR hOmega⟩

/-- Canonical image of `polarTensorTestSpace` in `KWHx612.physicalDomain` via
`KWHx644.testEquiv`. -/
noncomputable def polarTensorPhysicalDomain (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hphi_cpt : HasCompactSupport phi)
    (hR : tsupport phi ⊆ Ioo 0 rho)
    (hOmega : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)}) :
    KWHx612.physicalDomain :=
  KWHx644.testEquiv (polarTensorTestSpace c rho hrho a ha phi hphi hphi_cpt hR hOmega)

/-- Direct consumer theorem: imports all three conjuncts of `KWHx608.Test603` on
`packedTensor c a phi`, places its `KWHx644.testEquiv` image in `(KWHx644.T_d d hsm).domain`,
identifies the underlying `Carrier muX` class with `KWHx612.qLinear` via
`KWHx644.testEquiv_val`, and connects `KWHx644.T_d` to `KWHx637.T_d` and `KWHx608.action603`. -/
theorem polar_tensor_core_consumer (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hphi_cpt : HasCompactSupport phi)
    (hR : tsupport phi ⊆ Ioo 0 rho)
    (hOmega : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)})
    (d : KWTargetApproximation.Data) (hsm : KWMinimumTarget.ScalarSmooth d) :
    let u := polarTensorTestSpace c rho hrho a ha phi hphi hphi_cpt hR hOmega
    let v := polarTensorPhysicalDomain c rho hrho a ha phi hphi hphi_cpt hR hOmega
    ContDiff ℝ ∞ (packedTensor c a phi) ∧
    HasCompactSupport (packedTensor c a phi) ∧
    tsupport (packedTensor c a phi) ⊆ {x : X3 | 0 < x (2 : Fin 3)} ∧
    (v : Carrier muX) ∈ (KWHx644.T_d d hsm).domain ∧
    (v : Carrier muX) = KWHx612.qLinear u ∧
    KWHx644.T_d d hsm v = KWHx637.T_d d hsm u ∧
    (KWHx644.T_d d hsm v : X3 → CValue) =ᵐ[muX] KWHx608.action603 d u := by
  have htest := polar_tensor_test603 c rho hrho a ha phi hphi hphi_cpt hR hOmega
  refine ⟨htest.1, htest.2.1, htest.2.2, ?_, ?_, ?_, ?_⟩
  · exact (polarTensorPhysicalDomain c rho hrho a ha phi hphi hphi_cpt hR hOmega).property
  · exact KWHx644.testEquiv_val _
  · exact KWHx644.T_d_apply d hsm _
  · exact KWHx644.T_d_rep d hsm _

theorem tsupport_zero_phi : tsupport (0 : ℝ → ℂ) = ∅ := by
  simp [tsupport]

theorem tsupport_Sigma_zero :
    tsupport (fun omega : Sphere3 => (0 : Euc3 → Cflat) (omega : Euc3)) = ∅ := by
  change tsupport (0 : Sphere3 → Cflat) = ∅
  simp [tsupport]

theorem packedTensor_zero_phi (c : ℝ) (a : Euc3 → Cflat) :
    packedTensor c a 0 = 0 :=
  packedTensor_eq_zero_of_tsupport_phi_empty c a 0 tsupport_zero_phi

theorem packedTensor_zero_a (c : ℝ) (phi : ℝ → ℂ) :
    packedTensor c 0 phi = 0 :=
  packedTensor_eq_zero_of_tsupport_sphere_empty c 0 phi tsupport_Sigma_zero

theorem polar_tensor_test603_zero_phi (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (hOmega : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)}) :
    KWHx608.Test603 (packedTensor c a 0) :=
  polar_tensor_test603 c rho hrho a ha 0 contDiff_const HasCompactSupport.zero
    (by rw [tsupport_zero_phi]; exact empty_subset _) hOmega

theorem polar_tensor_test603_zero_a (c rho : ℝ) (hrho : 0 < rho)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hphi_cpt : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho) :
    KWHx608.Test603 (packedTensor c 0 phi) :=
  polar_tensor_test603 c rho hrho 0 contDiff_const phi hphi hphi_cpt hR
    (by rw [tsupport_Sigma_zero]; exact empty_subset _)

/-- Combined zero-test witness (`phi = 0`, `a = 0`) recording empty radial and angular
closed supports, identically zero packed tensor, and `Test603` admissibility. -/
theorem zero_both_test603 (c rho : ℝ) (hrho : 0 < rho) :
    tsupport (0 : ℝ → ℂ) = ∅ ∧
    tsupport (fun omega : Sphere3 => (0 : Euc3 → Cflat) (omega : Euc3)) = ∅ ∧
    packedTensor c (0 : Euc3 → Cflat) (0 : ℝ → ℂ) = 0 ∧
    KWHx608.Test603 (packedTensor c (0 : Euc3 → Cflat) (0 : ℝ → ℂ)) := by
  refine ⟨tsupport_zero_phi, tsupport_Sigma_zero, packedTensor_zero_phi c 0, ?_⟩
  exact polar_tensor_test603_zero_phi c rho hrho 0 contDiff_const
    (by rw [tsupport_Sigma_zero]; exact empty_subset _)

/-- Explicit smooth radial bump function supported in `[5/4, 7/4] ⊆ (1, 2)` and equal to `1`
at `t = 3/2`. -/
noncomputable def radialReal (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * (t - 5 / 4)) * Real.smoothTransition (4 * (7 / 4 - t))

noncomputable def phiWitness (t : ℝ) : ℂ :=
  (radialReal t : ℂ)

theorem contDiff_radialReal : ContDiff ℝ ∞ radialReal := by
  unfold radialReal
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => 4 * (t - 5 / 4)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => 4 * (7 / 4 - t)) :=
    contDiff_const.mul (contDiff_const.sub contDiff_id)
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

theorem contDiff_phiWitness : ContDiff ℝ ∞ phiWitness :=
  Complex.ofRealCLM.contDiff.comp contDiff_radialReal

theorem radialReal_eq_zero_of_le (t : ℝ) (ht : t ≤ 5 / 4) : radialReal t = 0 := by
  unfold radialReal
  have hle : 4 * (t - 5 / 4) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul]

theorem radialReal_eq_zero_of_ge (t : ℝ) (ht : 7 / 4 ≤ t) : radialReal t = 0 := by
  unfold radialReal
  have hle : 4 * (7 / 4 - t) ≤ 0 := by linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

theorem support_phiWitness_subset_Icc :
    Function.support phiWitness ⊆ Icc (5 / 4 : ℝ) (7 / 4 : ℝ) := by
  intro t ht
  rw [Function.mem_support] at ht
  constructor
  · by_contra hlt
    push_neg at hlt
    apply ht
    unfold phiWitness
    rw [radialReal_eq_zero_of_le t (le_of_lt hlt), Complex.ofReal_zero]
  · by_contra hgt
    push_neg at hgt
    apply ht
    unfold phiWitness
    rw [radialReal_eq_zero_of_ge t (le_of_lt hgt), Complex.ofReal_zero]

theorem tsupport_phiWitness_subset_Icc :
    tsupport phiWitness ⊆ Icc (5 / 4 : ℝ) (7 / 4 : ℝ) :=
  closure_minimal support_phiWitness_subset_Icc isClosed_Icc

theorem tsupport_phiWitness_subset_Ioo_one_two :
    tsupport phiWitness ⊆ Ioo (1 : ℝ) (2 : ℝ) := by
  intro t ht
  have hIcc := tsupport_phiWitness_subset_Icc ht
  exact ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩

theorem tsupport_phiWitness_subset_Ioo_zero_three :
    tsupport phiWitness ⊆ Ioo (0 : ℝ) (3 : ℝ) := by
  intro t ht
  have h12 := tsupport_phiWitness_subset_Ioo_one_two ht
  exact ⟨by linarith [h12.1], by linarith [h12.2]⟩

theorem hasCompactSupport_phiWitness : HasCompactSupport phiWitness :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_phiWitness_subset_Icc

theorem radialReal_three_halves : radialReal (3 / 2) = 1 := by
  unfold radialReal
  have h1 : (4 : ℝ) * (3 / 2 - 5 / 4) = 1 := by norm_num
  have h2 : (4 : ℝ) * (7 / 4 - 3 / 2) = 1 := by norm_num
  rw [h1, h2, Real.smoothTransition.one_of_one_le (le_refl 1), mul_one]

theorem radialReal_three_halves_pos : 0 < radialReal (3 / 2) := by
  rw [radialReal_three_halves]
  exact zero_lt_one

theorem phiWitness_three_halves : phiWitness (3 / 2) = 1 := by
  unfold phiWitness
  rw [radialReal_three_halves, Complex.ofReal_one]

/-- Nonzero basis vector `e_0` in `Cflat = EuclideanSpace ℂ (Fin 24)`. -/
noncomputable def e0Flat : Cflat :=
  WithLp.toLp 2 (fun i : Fin 24 => if i = 0 then (1 : ℂ) else 0)

theorem e0Flat_zero : e0Flat 0 = 1 := by
  change (if (0 : Fin 24) = 0 then (1 : ℂ) else 0) = 1
  simp

theorem e0Flat_ne_zero : e0Flat ≠ 0 := by
  intro h
  have h0 : e0Flat 0 = 0 := by rw [h]; rfl
  rw [e0Flat_zero] at h0
  exact one_ne_zero h0

/-- Smooth angular cutoff on `Euc3` supported in `{q | 1/2 ≤ q 2}` and equal to `1` at the
north pole `(0, 0, 1)`. -/
noncomputable def angularScale (q : Euc3) : ℝ :=
  Real.smoothTransition (4 * (q (2 : Fin 3) - 1 / 2))

noncomputable def aWitness (q : Euc3) : Cflat :=
  (angularScale q : ℂ) • e0Flat

theorem contDiff_angularScale : ContDiff ℝ ∞ angularScale := by
  unfold angularScale
  have hproj : ContDiff ℝ ∞ (fun q : Euc3 => q (2 : Fin 3)) :=
    (contDiff_piLp 2).mp (contDiff_id : ContDiff ℝ ∞ (id : Euc3 → Euc3)) (2 : Fin 3)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (hproj.sub contDiff_const))

theorem contDiff_aWitness : ContDiff ℝ ∞ aWitness := by
  rw [contDiff_piLp 2]
  intro i
  change ContDiff ℝ ∞ (fun q : Euc3 => (angularScale q : ℂ) * e0Flat i)
  exact (Complex.ofRealCLM.contDiff.comp contDiff_angularScale).mul contDiff_const

theorem angularScale_eq_zero_of_lt (q : Euc3) (hq : q (2 : Fin 3) ≤ 1 / 2) :
    angularScale q = 0 := by
  unfold angularScale
  have hle : 4 * (q (2 : Fin 3) - 1 / 2) ≤ 0 := by linarith
  exact Real.smoothTransition.zero_of_nonpos hle

theorem tsupport_aWitness_sphere_subset_half :
    tsupport (fun omega : Sphere3 => aWitness (omega : Euc3)) ⊆
      {omega : Sphere3 | (1 / 2 : ℝ) ≤ (omega : Euc3) (2 : Fin 3)} := by
  refine closure_minimal ?_ ?_
  · intro omega homega
    rw [Function.mem_support] at homega
    change (1 / 2 : ℝ) ≤ (omega : Euc3) (2 : Fin 3)
    by_contra hlt
    push_neg at hlt
    apply homega
    unfold aWitness
    rw [angularScale_eq_zero_of_lt (omega : Euc3) (le_of_lt hlt), Complex.ofReal_zero, zero_smul]
  ·exact isClosed_le continuous_const
      (((EuclideanSpace.proj (2 : Fin 3)).continuous).comp continuous_subtype_val)

theorem tsupport_aWitness_sphere_subset_pos :
    tsupport (fun omega : Sphere3 => aWitness (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)} := by
  intro omega homega
  have hhalf : (1 / 2 : ℝ) ≤ (omega : Euc3) (2 : Fin 3) :=
    tsupport_aWitness_sphere_subset_half homega
  change 0 < (omega : Euc3) (2 : Fin 3)
  linarith

noncomputable def northPole : Euc3 :=
  WithLp.toLp 2 (fun j : Fin 3 => if j = 2 then (1 : ℝ) else 0)

theorem angularScale_northPole : angularScale northPole = 1 := by
  unfold angularScale
  have hnp2 : northPole (2 : Fin 3) = 1 := by
    change (if (2 : Fin 3) = 2 then (1 : ℝ) else 0) = 1
    simp
  rw [hnp2]
  have hge : (1 : ℝ) ≤ 4 * (1 - 1 / 2) := by norm_num
  exact Real.smoothTransition.one_of_one_le hge

theorem angularScale_northPole_pos : 0 < angularScale northPole := by
  rw [angularScale_northPole]
  exact zero_lt_one

theorem aWitness_northPole : aWitness northPole = e0Flat := by
  unfold aWitness
  rw [angularScale_northPole, Complex.ofReal_one, one_smul]

/-- Evaluation point `xPos = (0, 0, 3/2)` in the upper half-space. -/
noncomputable def xPos : X3 :=
  fun j : Fin 3 => if j = 2 then (3 / 2 : ℝ) else 0

theorem radius_zero_xPos : radius 0 xPos = 3 / 2 := by
  unfold radius xPos
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  simp [h0, h1]
  have hsq : ((3 : ℝ) / 2) ^ 2 = (3 / 2 : ℝ) ^ 2 := rfl
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]

theorem xPos_ne_center_zero : xPos ≠ center 0 := by
  intro h
  have h2 : xPos (2 : Fin 3) = center 0 (2 : Fin 3) := congrFun h (2 : Fin 3)
  change (if (2 : Fin 3) = 2 then (3 / 2 : ℝ) else 0) =
    (if (2 : Fin 3) = 0 then (0 : ℝ) else 0) at h2
  norm_num at h2

theorem direction_zero_xPos : direction 0 xPos = northPole := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  ext j
  fin_cases j
  · change (xPos 0 - center 0 0) / radius 0 xPos = (if (0 : Fin 3) = 2 then (1 : ℝ) else 0)
    rw [radius_zero_xPos]
    unfold xPos center
    simp [h02]
  · change (xPos 1 - center 0 1) / radius 0 xPos = (if (1 : Fin 3) = 2 then (1 : ℝ) else 0)
    rw [radius_zero_xPos]
    unfold xPos center
    simp [h12]
  · change (xPos 2 - center 0 2) / radius 0 xPos = (if (2 : Fin 3) = 2 then (1 : ℝ) else 0)
    rw [radius_zero_xPos]
    unfold xPos center
    simp [h20]

theorem packedTensor_witness_xPos_apply :
    packedTensor 0 aWitness phiWitness xPos (0, 0) = (2 / 3 : ℂ) := by
  change tensor 0 aWitness phiWitness xPos ⟨3 * (0 : Fin 8).val + (0 : Fin 3).val, by omega⟩ =
    (2 / 3 : ℂ)
  have hidx : (⟨3 * (0 : Fin 8).val + (0 : Fin 3).val, by omega⟩ : Fin 24) = 0 := rfl
  rw [hidx]
  unfold tensor
  rw [if_neg xPos_ne_center_zero, radius_zero_xPos, direction_zero_xPos,
    phiWitness_three_halves, aWitness_northPole]
  change ((1 : ℂ) / ((3 / 2 : ℝ) : ℂ)) * e0Flat 0 = (2 / 3 : ℂ)
  rw [e0Flat_zero]
  push_cast
  norm_num

theorem packedTensor_witness_xPos_ne_zero :
    packedTensor 0 aWitness phiWitness xPos ≠ 0 := by
  intro h
  have h00 : packedTensor 0 aWitness phiWitness xPos (0, 0) = 0 := by
    rw [h]
    rfl
  rw [packedTensor_witness_xPos_apply] at h00
  norm_num at h00

/-- Nonzero witness theorem at `c = 0, rho = 3`: jointly inhabits all guards of
`polar_tensor_test603` and produces a nonzero packed tensor at `(0, 0, 3/2)`. -/
theorem nonzero_witness_polar_tensor_test603 :
    (0 : ℝ) < 3 ∧
    ContDiff ℝ ∞ aWitness ∧
    ContDiff ℝ ∞ phiWitness ∧
    HasCompactSupport phiWitness ∧
    tsupport phiWitness ⊆ Ioo (1 : ℝ) (2 : ℝ) ∧
    tsupport phiWitness ⊆ Ioo (0 : ℝ) (3 : ℝ) ∧
    0 < radialReal (3 / 2) ∧
    tsupport (fun omega : Sphere3 => aWitness (omega : Euc3)) ⊆
      {omega : Sphere3 | (1 / 2 : ℝ) ≤ (omega : Euc3) (2 : Fin 3)} ∧
    tsupport (fun omega : Sphere3 => aWitness (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)} ∧
    0 < angularScale northPole ∧
    e0Flat ≠ 0 ∧
    KWHx608.Test603 (packedTensor 0 aWitness phiWitness) ∧
    packedTensor 0 aWitness phiWitness xPos ≠ 0 := by
  have hrho : (0 : ℝ) < 3 := by norm_num
  refine ⟨hrho, contDiff_aWitness, contDiff_phiWitness, hasCompactSupport_phiWitness,
    tsupport_phiWitness_subset_Ioo_one_two, tsupport_phiWitness_subset_Ioo_zero_three,
    radialReal_three_halves_pos, tsupport_aWitness_sphere_subset_half,
    tsupport_aWitness_sphere_subset_pos, angularScale_northPole_pos, e0Flat_ne_zero, ?_,
    packedTensor_witness_xPos_ne_zero⟩
  exact polar_tensor_test603 0 3 hrho aWitness contDiff_aWitness phiWitness
    contDiff_phiWitness hasCompactSupport_phiWitness
    tsupport_phiWitness_subset_Ioo_zero_three tsupport_aWitness_sphere_subset_pos

/-- Constant ambient vector field `aConst = fun _ => e0Flat` for the semantic negative check:
retains global smoothness while dropping the upper-hemisphere support guard. -/
noncomputable def aConst : Euc3 → Cflat :=
  fun _ => e0Flat

theorem contDiff_aConst : ContDiff ℝ ∞ aConst :=
  contDiff_const

/-- Evaluation point `xNeg = (0, 0, -3/2)` in the lower half-space. -/
noncomputable def xNeg : X3 :=
  fun j : Fin 3 => if j = 2 then (-3 / 2 : ℝ) else 0

theorem radius_zero_xNeg : radius 0 xNeg = 3 / 2 := by
  unfold radius xNeg
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  simp [h0, h1]
  have hsq : ((-3 : ℝ) / 2) ^ 2 = (3 / 2 : ℝ) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]

theorem xNeg_ne_center_zero : xNeg ≠ center 0 := by
  intro h
  have h2 : xNeg (2 : Fin 3) = center 0 (2 : Fin 3) := congrFun h (2 : Fin 3)
  change (if (2 : Fin 3) = 2 then (-3 / 2 : ℝ) else 0) =
    (if (2 : Fin 3) = 0 then (0 : ℝ) else 0) at h2
  norm_num at h2

theorem packedTensor_aConst_xNeg_apply :
    packedTensor 0 aConst phiWitness xNeg (0, 0) = (2 / 3 : ℂ) := by
  change tensor 0 aConst phiWitness xNeg ⟨3 * (0 : Fin 8).val + (0 : Fin 3).val, by omega⟩ =
    (2 / 3 : ℂ)
  have hidx : (⟨3 * (0 : Fin 8).val + (0 : Fin 3).val, by omega⟩ : Fin 24) = 0 := rfl
  rw [hidx]
  unfold tensor aConst
  rw [if_neg xNeg_ne_center_zero, radius_zero_xNeg, phiWitness_three_halves]
  change ((1 : ℂ) / ((3 / 2 : ℝ) : ℂ)) * e0Flat 0 = (2 / 3 : ℂ)
  rw [e0Flat_zero]
  push_cast
  norm_num

theorem packedTensor_aConst_xNeg_ne_zero :
    packedTensor 0 aConst phiWitness xNeg ≠ 0 := by
  intro h
  have h00 : packedTensor 0 aConst phiWitness xNeg (0, 0) = 0 := by
    rw [h]
    rfl
  rw [packedTensor_aConst_xNeg_apply] at h00
  norm_num at h00

theorem not_tsupport_packedTensor_aConst_subset_pos :
    ¬ (tsupport (packedTensor 0 aConst phiWitness) ⊆ {x : X3 | 0 < x (2 : Fin 3)}) := by
  intro hsub
  have hx_mem : xNeg ∈ tsupport (packedTensor 0 aConst phiWitness) :=
    subset_tsupport _ (Function.mem_support.mpr packedTensor_aConst_xNeg_ne_zero)
  have hx_pos : 0 < xNeg (2 : Fin 3) := hsub hx_mem
  change 0 < (if (2 : Fin 3) = 2 then (-3 / 2 : ℝ) else 0) at hx_pos
  norm_num at hx_pos

theorem not_test603_packedTensor_aConst :
    ¬ KWHx608.Test603 (packedTensor 0 aConst phiWitness) := by
  intro htest
  exact not_tsupport_packedTensor_aConst_subset_pos htest.2.2

/-- Semantic negative check theorem: with `c = 0, rho = 3`, radial bump `phiWitness`, and
constant ambient `aConst = fun _ => e0Flat`, global smoothness and compact support of
`packedTensor 0 aConst phiWitness` still hold, but the value at `(0, 0, -3/2)` is nonzero, so
upper-half-space closed support containment and `KWHx608.Test603` both fail. -/
theorem semantic_negative_constant_ambient :
    ContDiff ℝ ∞ aConst ∧
    ContDiff ℝ ∞ (packedTensor 0 aConst phiWitness) ∧
    HasCompactSupport (packedTensor 0 aConst phiWitness) ∧
    packedTensor 0 aConst phiWitness xNeg ≠ 0 ∧
    ¬ (tsupport (packedTensor 0 aConst phiWitness) ⊆ {x : X3 | 0 < x (2 : Fin 3)}) ∧
    ¬ KWHx608.Test603 (packedTensor 0 aConst phiWitness) := by
  refine ⟨contDiff_aConst, ?_, ?_, packedTensor_aConst_xNeg_ne_zero,
    not_tsupport_packedTensor_aConst_subset_pos, not_test603_packedTensor_aConst⟩
  · exact contDiff_packedTensor 0 3 aConst contDiff_aConst phiWitness
      contDiff_phiWitness tsupport_phiWitness_subset_Ioo_zero_three
  · exact hasCompactSupport_packedTensor 0 aConst phiWitness
      hasCompactSupport_phiWitness

end Input2PolarTensorCore946
