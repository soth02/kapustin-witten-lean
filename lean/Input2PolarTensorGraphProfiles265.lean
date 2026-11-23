import Input2PolarTensorAction259
import Input2PolarNullTransport925
import Input2AmbientPolarProduct243
set_option autoImplicit false
open MeasureTheory Set KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open scoped ContDiff ENNReal BigOperators
namespace Input2PolarTensorGraphProfiles265

theorem real_smul_eq_complex_smul (r : ℝ) (v : CValue) :
    r • v = (r : ℂ) • v := by
  ext rk
  rfl

theorem polarPoint_eq_polarMap (c : ℝ) (p : ℝ × Sphere3) :
    Input2PolarNullTransport925.polarPoint c p = polarMap c p := rfl

theorem profile_packedTensor_apply
    (c rho : ℝ) (a : Euc3 → Cflat) (phi : ℝ → ℂ) (p : ℝ × Sphere3) :
    Input2PolarNullTransport925.profile c rho (packedTensor c a phi) p =
      if 0 < p.1 ∧ p.1 < rho then
        phi p.1 • pack (a (p.2 : Euc3))
      else 0 := by
  unfold Input2PolarNullTransport925.profile
  by_cases hcut : 0 < p.1 ∧ p.1 < rho
  · rw [if_pos hcut, if_pos hcut]
    have hx : Input2PolarNullTransport925.polarPoint c p ≠ center c :=
      Input2PolarTensorDerivative957.polarMap_ne_center c p.1 hcut.1 p.2
    have hrad : radius c (Input2PolarNullTransport925.polarPoint c p) = p.1 :=
      Input2PolarTensorDerivative957.radius_polarMap c p.1 hcut.1 p.2
    have hdir : direction c (Input2PolarNullTransport925.polarPoint c p) = (p.2 : Euc3) :=
      Input2PolarTensorDerivative957.direction_polarMap c p.1 hcut.1 p.2
    have hp1 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcut.1)
    rw [Input2PolarTensorAction259.packedTensor_of_ne_center c a phi hx,
      hrad, hdir, real_smul_eq_complex_smul, smul_smul, mul_div_cancel₀ _ hp1]
  · rw [if_neg hcut, if_neg hcut]

theorem profile_action603_packedTensor_apply
    (d : KWTargetApproximation.Data)
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hOmega : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)})
    (p : ℝ × Sphere3) :
    Input2PolarNullTransport925.profile c rho
        (KWHx608.action603 d (packedTensor c a phi)) p =
      if 0 < p.1 ∧ p.1 < rho then
        let n : Euc3 := (p.2 : Euc3)
        let h : CValue := pack (a n)
        let G : CValue := ∑ j : Fin 3,
          (n j : ℂ) • KWPairPrincipal314.principal j h
        let Ttan : CValue := ∑ j : Fin 3,
          KWPairPrincipal314.principal j
            (pack (fderiv ℝ a n
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
                  (Pi.single j (1 : ℝ)) -
                (n j) • n)))
        (deriv phi p.1) • G +
          (phi p.1 / (p.1 : ℂ)) • (Ttan - G) +
          phi p.1 • KWPairConsumer330.potential d
            (Input2PolarNullTransport925.polarPoint c p) h
      else 0 := by
  unfold Input2PolarNullTransport925.profile
  by_cases hcut : 0 < p.1 ∧ p.1 < rho
  · rw [if_pos hcut, if_pos hcut]
    dsimp only
    have hx : Input2PolarNullTransport925.polarPoint c p ≠ center c :=
      Input2PolarTensorDerivative957.polarMap_ne_center c p.1 hcut.1 p.2
    have hrad : radius c (Input2PolarNullTransport925.polarPoint c p) = p.1 :=
      Input2PolarTensorDerivative957.radius_polarMap c p.1 hcut.1 p.2
    have hdir : direction c (Input2PolarNullTransport925.polarPoint c p) = (p.2 : Euc3) :=
      Input2PolarTensorDerivative957.direction_polarMap c p.1 hcut.1 p.2
    have hact :=
      Input2PolarTensorAction259.polar_tensor_action d c rho hrho a ha phi hphi hc hR hOmega
        (Input2PolarNullTransport925.polarPoint c p) hx
    dsimp only at hact
    rw [hrad, hdir] at hact
    rw [real_smul_eq_complex_smul, hact]
  · rw [if_neg hcut, if_neg hcut]

theorem polar_tensor_graph_profiles
    (d : KWTargetApproximation.Data) (hsm : KWMinimumTarget.ScalarSmooth d)
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hOmega : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)}) :
  let T := KWHx644.T_d d hsm
  let t : T.domain :=
    polarTensorPhysicalDomain c rho hrho a ha phi hphi hc hR hOmega
  let nu : Measure (ℝ × Sphere3) :=
    (volume : Measure ℝ).prod Input2PolarNullTransport925.sigma
  let theta : ℝ × Sphere3 → CValue := fun p =>
    if 0 < p.1 ∧ p.1 < rho then
      phi p.1 • pack (a (p.2 : Euc3)) else 0
  let D : ℝ × Sphere3 → CValue := fun p =>
    if 0 < p.1 ∧ p.1 < rho then
      let n : Euc3 := (p.2 : Euc3)
      let h : CValue := pack (a n)
      let G : CValue := ∑ j : Fin 3,
        (n j : ℂ) • KWPairPrincipal314.principal j h
      let Ttan : CValue := ∑ j : Fin 3,
        KWPairPrincipal314.principal j
          (pack (fderiv ℝ a n
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
                (Pi.single j (1 : ℝ)) -
              (n j) • n)))
      (deriv phi p.1) • G +
        (phi p.1 / (p.1 : ℂ)) • (Ttan - G) +
        phi p.1 • KWPairConsumer330.potential d
          (Input2PolarNullTransport925.polarPoint c p) h
    else 0
  Input2PolarNullTransport925.profile c rho
      ((t : Carrier muX) : X3 → CValue) =ᵐ[nu] theta ∧
    Input2PolarNullTransport925.profile c rho
      (T t : X3 → CValue) =ᵐ[nu] D ∧
    MemLp theta 2 nu ∧ MemLp D 2 nu := by
  intro T t nu theta D
  let u : KWHx612.testSpace :=
    polarTensorTestSpace c rho hrho a ha phi hphi hc hR hOmega
  have ht_rep : ((t : Carrier muX) : X3 → CValue) =ᵐ[muX] packedTensor c a phi :=
    KWHx612.q_rep (packedTensor c a phi)
      (polar_tensor_test603 c rho hrho a ha phi hphi hc hR hOmega)
  have hTt_rep : (T t : X3 → CValue) =ᵐ[muX] KWHx608.action603 d (packedTensor c a phi) :=
    KWHx644.T_d_rep d hsm u
  have htheta_eq :
      Input2PolarNullTransport925.profile c rho (packedTensor c a phi) = theta :=
    funext (profile_packedTensor_apply c rho a phi)
  have hD_eq :
      Input2PolarNullTransport925.profile c rho
        (KWHx608.action603 d (packedTensor c a phi)) = D :=
    funext (profile_action603_packedTensor_apply d c rho hrho a ha phi hphi hc hR hOmega)
  have hprof_t :
      Input2PolarNullTransport925.profile c rho
        ((t : Carrier muX) : X3 → CValue) =ᵐ[nu] theta := by
    rw [← htheta_eq]
    exact Input2PolarNullTransport925.profile_congr c rho hrho _ _ ht_rep
  have hprof_Tt :
      Input2PolarNullTransport925.profile c rho
        (T t : X3 → CValue) =ᵐ[nu] D := by
    rw [← hD_eq]
    exact Input2PolarNullTransport925.profile_congr c rho hrho _ _ hTt_rep
  rcases Input2AmbientPolarProduct243.exists_complex_product_polar_map c rho hrho with ⟨J, _, hJ⟩
  have hmem_theta : MemLp theta 2 nu :=
    MemLp.ae_eq ((hJ (t : Carrier muX)).1.trans hprof_t) (Lp.memLp (J (t : Carrier muX)))
  have hmem_D : MemLp D 2 nu :=
    MemLp.ae_eq ((hJ (T t)).1.trans hprof_Tt) (Lp.memLp (J (T t)))
  exact ⟨hprof_t, hprof_Tt, hmem_theta, hmem_D⟩

end Input2PolarTensorGraphProfiles265
