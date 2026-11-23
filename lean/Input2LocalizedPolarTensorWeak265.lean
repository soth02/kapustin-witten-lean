import Input2PolarTensorGraphProfiles265
import Input2CommonAmbientPolar243
import Density644R277
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
open MeasureTheory Set KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open scoped ContDiff ENNReal BigOperators
namespace Input2LocalizedPolarTensorWeak265

theorem measurableSet_puncturedBall (c rho : ℝ) :
    MeasurableSet {y : X3 | 0 < (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
      (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2 < rho ^ 2} := by
  have hQ_meas : Measurable (fun y : X3 => (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2) :=
    (((measurable_pi_apply (0 : Fin 3)).sub measurable_const).pow_const 2 |>.add
      ((measurable_pi_apply (1 : Fin 3)).pow_const 2)).add
      ((measurable_pi_apply (2 : Fin 3)).pow_const 2)
  exact (measurableSet_lt measurable_const hQ_meas).inter
    (measurableSet_lt hQ_meas measurable_const)

theorem integrable_inner_of_memLp
    {u v : ℝ × Sphere3 → CValue}
    (hu : MemLp u 2 ((volume : Measure ℝ).prod Input2PolarNullTransport925.sigma))
    (hv : MemLp v 2 ((volume : Measure ℝ).prod Input2PolarNullTransport925.sigma)) :
    Integrable (fun p : ℝ × Sphere3 => inner (𝕜 := ℂ) (u p) (v p))
      ((volume : Measure ℝ).prod Input2PolarNullTransport925.sigma) := by
  let nu : Measure (ℝ × Sphere3) :=
    (volume : Measure ℝ).prod Input2PolarNullTransport925.sigma
  have hae :
      (fun p : ℝ × Sphere3 =>
        inner (𝕜 := ℂ) ((hu.toLp u : Lp CValue 2 nu) p)
          ((hv.toLp v : Lp CValue 2 nu) p)) =ᵐ[nu]
        (fun p : ℝ × Sphere3 => inner (𝕜 := ℂ) (u p) (v p)) := by
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with p hpu hpv
    show inner (𝕜 := ℂ) ((hu.toLp u : Lp CValue 2 nu) p)
        ((hv.toLp v : Lp CValue 2 nu) p) =
      inner (𝕜 := ℂ) (u p) (v p)
    rw [hpu, hpv]
  exact (integrable_congr hae).mp (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hv.toLp v))

theorem inner_lp_eq_integral_of_ae
    {U V : Lp CValue 2 ((volume : Measure ℝ).prod Input2PolarNullTransport925.sigma)}
    {u v : ℝ × Sphere3 → CValue}
    (hU : ((U : Lp CValue 2 ((volume : Measure ℝ).prod Input2PolarNullTransport925.sigma)) :
      ℝ × Sphere3 → CValue) =ᵐ[(volume : Measure ℝ).prod Input2PolarNullTransport925.sigma] u)
    (hV : ((V : Lp CValue 2 ((volume : Measure ℝ).prod Input2PolarNullTransport925.sigma)) :
      ℝ × Sphere3 → CValue) =ᵐ[(volume : Measure ℝ).prod Input2PolarNullTransport925.sigma] v) :
    inner (𝕜 := ℂ) U V =
      ∫ p, inner (𝕜 := ℂ) (u p) (v p)
        ∂((volume : Measure ℝ).prod Input2PolarNullTransport925.sigma) := by
  rw [L2.inner_def (𝕜 := ℂ) U V]
  refine integral_congr_ae ?_
  filter_upwards [hU, hV] with p hpU hpV
  show inner (𝕜 := ℂ) (U p) (V p) = inner (𝕜 := ℂ) (u p) (v p)
  rw [hpU, hpV]

theorem localized_polar_tensor_weak_equation
    (d : KWTargetApproximation.Data) (hsm : KWMinimumTarget.ScalarSmooth d)
    (c rho : ℝ) (hrho : 0 < rho)
    (a : Euc3 → Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ → ℂ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (hR : tsupport phi ⊆ Ioo 0 rho)
    (hOmega : tsupport (fun omega : Sphere3 => a (omega : Euc3)) ⊆
      {omega : Sphere3 | 0 < (omega : Euc3) (2 : Fin 3)})
    (z : (LinearPMap.adjoint (KWHx644.T_d d hsm)).domain)
    (hz : ∀ᵐ x ∂muX,
      x ∉ {y : X3 | 0 < (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
        (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2 < rho ^ 2} →
      ((z : Carrier muX) : X3 → CValue) x = 0)
    (hAz : ∀ᵐ x ∂muX,
      x ∉ {y : X3 | 0 < (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
        (y 0 - c) ^ 2 + y 1 ^ 2 + y 2 ^ 2 < rho ^ 2} →
      (LinearPMap.adjoint (KWHx644.T_d d hsm) z : X3 → CValue) x = 0) :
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
  have hB_meas : MeasurableSet B := measurableSet_puncturedBall c rho
  have hJ_Tt_z :
      inner (𝕜 := ℂ) (J (T t)) (J (z : Carrier muX)) =
        inner (𝕜 := ℂ) (T t) (z : Carrier muX) :=
    Input2CommonAmbientPolar243.inner_eq_of_supported
      hB_meas J hinner_B (T t) (z : Carrier muX) (Or.inr hz)
  have hJ_t_Az :
      inner (𝕜 := ℂ) (J (t : Carrier muX)) (J (A z)) =
        inner (𝕜 := ℂ) (t : Carrier muX) (A z) :=
    Input2CommonAmbientPolar243.inner_eq_of_supported
      hB_meas J hinner_B (t : Carrier muX) (A z) (Or.inr hAz)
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

end Input2LocalizedPolarTensorWeak265
