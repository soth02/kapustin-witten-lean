import Input2LocalizedPolarTensorWeak265
import Input2KnotDefectMass
open MeasureTheory Set KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946 Input2LocalizedPolarTensorWeak265
open scoped ContDiff ENNReal BigOperators
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

theorem tensor_support_ball (c ρ : ℝ) (hρ : 0<ρ) (a : Euc3→Cflat) (φ : ℝ→ℂ)
    (hc : HasCompactSupport φ) (hR : tsupport φ⊆Ioo 0 ρ) :
    tsupport (packedTensor c a φ) ⊆ {y : X3 | 0<(y 0-c)^2+y 1^2+y 2^2 ∧ (y 0-c)^2+y 1^2+y 2^2<ρ^2} := by
  intro x hx
  obtain ⟨⟨R,n⟩,hm,rfl⟩ := (tsupport_packedTensor_subset_polarMap_image c a φ hc).2 hx
  have hr := hR hm.1
  have h := sq_radius c (polarMap c (R,n))
  rw [Input2PolarTensorDerivative957.radius_polarMap c R hr.1 n] at h
  change R^2 = _ at h
  change 0<sqRadius c _ ∧ sqRadius c _<ρ^2
  rw [←h]
  exact ⟨sq_pos_of_pos hr.1,by nlinarith [(sq_lt_sq₀ hr.1.le hρ.le).2 hr.2]⟩

/-- The original adjoint identity against the literal polar test and its whole physical action,
for every centre, retaining the full global state at both ends of the pairing. -/
theorem unrestricted
    (d : KWTargetApproximation.Data) (hsm : KWMinimumTarget.ScalarSmooth d)
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hOmega : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)})
    (z : (LinearPMap.adjoint (KWHx644.T_d d hsm)).domain) :
  let A := LinearPMap.adjoint (KWHx644.T_d d hsm)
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
  let qz : ℝ × Sphere3 → CValue :=
    Input2PolarNullTransport925.profile c rho
      ((z : Carrier muX) : X3 → CValue)
  let qAz : ℝ × Sphere3 → CValue :=
    Input2PolarNullTransport925.profile c rho (A z : X3 → CValue)
  let ell : ℝ × Sphere3 → ℂ := fun p => inner (𝕜 := ℂ) (D p) (qz p)
  let m : ℝ × Sphere3 → ℂ := fun p => inner (𝕜 := ℂ) (theta p) (qAz p)
  Integrable ell nu ∧ Integrable m nu ∧
    (∫ p, ell p ∂nu) = (∫ p, m p ∂nu) ∧
    Integrable (fun R => ∫ omega, ell (R, omega)
      ∂Input2PolarNullTransport925.sigma) (volume : Measure ℝ) ∧
    Integrable (fun R => ∫ omega, m (R, omega)
      ∂Input2PolarNullTransport925.sigma) (volume : Measure ℝ) ∧
    (∫ R, (∫ omega, ell (R, omega) ∂Input2PolarNullTransport925.sigma)
      ∂(volume : Measure ℝ)) =
      ∫ R, (∫ omega, m (R, omega) ∂Input2PolarNullTransport925.sigma)
        ∂(volume : Measure ℝ) := by
  intro A nu theta D qz qAz ell m
  let T := KWHx644.T_d d hsm
  let t : T.domain :=
    polarTensorPhysicalDomain c rho hrho a ha phi hphi hc hR hOmega
  let B : Set X3 :=
    {y : X3 | 0 < (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
      (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2 < rho ^ 2}
  obtain ⟨hprof_t, hprof_Tt, hmem_theta, hmem_D⟩ :=
    Input2PolarTensorGraphProfiles265.polar_tensor_graph_profiles
      d hsm c rho hrho a ha phi hphi hc hR hOmega
  rcases Input2AmbientPolarProduct243.exists_complex_product_polar_map c rho hrho with ⟨J, _, hJ⟩
  have hJt_theta :
      (((J (t : Carrier muX) : Lp CValue 2 nu) : ℝ × Sphere3 → CValue) =ᵐ[nu] theta) :=
    (hJ (t : Carrier muX)).1.trans hprof_t
  have hJTt_D :
      (((J (T t) : Lp CValue 2 nu) : ℝ × Sphere3 → CValue) =ᵐ[nu] D) :=
    (hJ (T t)).1.trans hprof_Tt
  have hJz_qz :
      (((J (z : Carrier muX) : Lp CValue 2 nu) : ℝ × Sphere3 → CValue) =ᵐ[nu] qz) :=
    (hJ (z : Carrier muX)).1
  have hJAz_qAz :
      (((J (A z) : Lp CValue 2 nu) : ℝ × Sphere3 → CValue) =ᵐ[nu] qAz) :=
    (hJ (A z)).1
  have hmem_qz : MemLp qz 2 nu :=
    MemLp.ae_eq hJz_qz (Lp.memLp (J (z : Carrier muX)))
  have hmem_qAz : MemLp qAz 2 nu :=
    MemLp.ae_eq hJAz_qAz (Lp.memLp (J (A z)))
  have hint_ell : Integrable ell nu :=
    integrable_inner_of_memLp hmem_D hmem_qz
  have hint_m : Integrable m nu :=
    integrable_inner_of_memLp hmem_theta hmem_qAz
  have hinner_B : ∀ u w : Carrier muX,
      inner (𝕜 := ℂ) (J u) (J w) =
        ∫ x in B, inner (𝕜 := ℂ) ((u : X3 → CValue) x) ((w : X3 → CValue) x) ∂muX :=
    fun u w => Input2CommonAmbientPolar243.restricted_inner_eq_of_norm_sq
      B J (fun v => (hJ v).2.2) u w
  have hsp := tensor_support_ball c rho hrho a phi hc hR
  let u := polarTensorTestSpace c rho hrho a ha phi hphi hc hR hOmega
  have ht := KWHx612.q_rep (packedTensor c a phi)
      (polar_tensor_test603 c rho hrho a ha phi hphi hc hR hOmega)
  have hTt := KWHx644.T_d_rep d hsm u
  have hz : ∀ᵐ x ∂muX, x∉B → ((t : Carrier muX) : X3→CValue) x=0 := by
    filter_upwards [ht] with x hx
    intro h
    exact hx.trans (Function.nmem_support.mp (fun hs=>h (hsp (subset_tsupport _ hs))))
  have hAz : ∀ᵐ x ∂muX, x∉B → (T t : X3→CValue) x=0 := by
    filter_upwards [hTt] with x hx
    intro h
    exact hx.trans (KWHx608.action_zero_off_support d _ _ (fun hs=>h (hsp hs)))
  have hB_meas : MeasurableSet B := measurableSet_puncturedBall c rho
  have hJ_Tt_z :
      inner (𝕜 := ℂ) (J (T t)) (J (z : Carrier muX)) =
        inner (𝕜 := ℂ) (T t) (z : Carrier muX) :=
    Input2CommonAmbientPolar243.inner_eq_of_supported
      hB_meas J hinner_B (T t) (z : Carrier muX) (Or.inl hAz)
  have hJ_t_Az :
      inner (𝕜 := ℂ) (J (t : Carrier muX)) (J (A z)) =
        inner (𝕜 := ℂ) (t : Carrier muX) (A z) :=
    Input2CommonAmbientPolar243.inner_eq_of_supported
      hB_meas J hinner_B (t : Carrier muX) (A z) (Or.inl hz)
  have hadj :
      inner (𝕜 := ℂ) (T t) (z : Carrier muX) =
        inner (𝕜 := ℂ) (t : Carrier muX) (A z) :=
    (LinearPMap.adjoint_isFormalAdjoint (KWHx644.T_d_dense d hsm)).symm t z
  have hJ_eq :
      inner (𝕜 := ℂ) (J (T t)) (J (z : Carrier muX)) =
        inner (𝕜 := ℂ) (J (t : Carrier muX)) (J (A z)) :=
    hJ_Tt_z.trans (hadj.trans hJ_t_Az.symm)
  have hprod_eq : (∫ p, ell p ∂nu) = (∫ p, m p ∂nu) :=
    (inner_lp_eq_integral_of_ae hJTt_D hJz_qz).symm.trans
      (hJ_eq.trans (inner_lp_eq_integral_of_ae hJt_theta hJAz_qAz))
  have hint_ell_R :
      Integrable (fun R => ∫ omega, ell (R, omega)
        ∂Input2PolarNullTransport925.sigma) (volume : Measure ℝ) :=
    hint_ell.integral_prod_left
  have hint_m_R :
      Integrable (fun R => ∫ omega, m (R, omega)
        ∂Input2PolarNullTransport925.sigma) (volume : Measure ℝ) :=
    hint_m.integral_prod_left
  have hiter_eq :
      (∫ R, (∫ omega, ell (R, omega) ∂Input2PolarNullTransport925.sigma)
        ∂(volume : Measure ℝ)) =
        ∫ R, (∫ omega, m (R, omega) ∂Input2PolarNullTransport925.sigma)
          ∂(volume : Measure ℝ) :=
    (integral_prod ell hint_ell).symm.trans (hprod_eq.trans (integral_prod m hint_m))
  exact ⟨hint_ell, hint_m, hprod_eq, hint_ell_R, hint_m_R, hiter_eq⟩

end Input2KnotRecovery
