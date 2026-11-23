import Input2OrdinaryHeightTestGeometry181
import Input2OrdinaryAdjointCurrent172
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff BigOperators ENNReal InnerProductSpace ComplexInnerProductSpace
namespace Input2OrdinaryHeightCurrent182
theorem ordinary_height_current
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
  (K : Set X3) (hK : IsCompact K)
  (hB : ∀ x ∈ K,
    0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1])
  (hu : ∀ᵐ x ∂muX, x ∉ K →
    ((u : Carrier muX) : X3 → CValue) x = 0) :
  let B : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  let R : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x)
  let Ri : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let X : (Fin 3 → ℝ) → Fin 3 → CValue → CValue := fun x j z =>
    Ri x (fderiv ℝ (fun p : Fin 3 → ℝ => R p z) x (Pi.single j 1))
  let WN : (Fin 3 → ℝ) → CValue → CValue := fun x z =>
    (∑ j : Fin 3, G j (X x j z)) +
      Ri x (KWPairConsumer330.potential d x (R x z)) -
      (x 2)⁻¹ • M z
  let u0 : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let g0 : X3 → CValue :=
    ((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue)
  let w : X3 → CValue := fun x => Ri x (u0 x)
  let F : X3 → CValue := fun x => Ri x (g0 x) - WN x (w x)
  let alpha : CValue → CValue := Input2OrdinaryModelPolynomial141.alphaC
  let beta : CValue → CValue := Input2OrdinaryModelCurrent141.betaC
  let q : X3 → ℝ := fun x => (⟪beta (w x), w x⟫_ℂ).re
  let Sforce : X3 → ℝ := fun x =>
    (2 / x 2) * (‖w x‖ ^ 2 + ((1 : ℝ) / 9) *
      ‖alpha (alpha (w x)) - w x‖ ^ 2) +
      2 * (⟪beta (-(G 2 (F x))), w x⟫_ℂ).re
  ∀ h : ℝ, 0 < h →
    let nu : Measure X3 := muX.restrict {x : X3 | x 2 < h}
    ∀ phi : ℝ → ℝ, ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioo 0 h →
      Integrable (fun x : X3 => deriv phi (x 2) * q x) nu ∧
        Integrable (fun x : X3 => phi (x 2) * Sforce x) nu ∧
        (∫ x : X3, deriv phi (x 2) * q x ∂nu) =
          -(∫ x : X3, phi (x 2) * Sforce x ∂nu) := by
  intro B c s R Ri G M X WN u0 g0 w F alpha beta q Sforce h hh nu phi hphi_smooth hphi_cs hphi_sub
  rcases Input2OrdinaryHeightTestGeometry181.ordinary_height_test_geometry d K hK hB with
    ⟨tau, _, _, _, _, _, hgeom⟩
  rcases hgeom h hh phi hphi_smooth hphi_cs hphi_sub with
    ⟨lo, hi, hlo, hlh, _, _, rho, chi,
      hrho, hrhob, hrhopos, hplateau, hchi, hc, hpos, hone, hB_chi,
      hpsi_smooth, hpsi_cs, hpsi_sub, hpsi_K⟩
  let psi : X3 → ℝ := fun x => tau (x 0, x 1) * phi (x 2)
  have hpsi_c1 : ContDiff ℝ 1 psi := hpsi_smooth.of_le (mod_cast le_top)
  let Ctan : Fin 3 → CValue → CValue := Input2OrdinaryModelCurrent141.CtanC
  let L : X3 → ℝ := fun x =>
    (⟪beta (w x), w x⟫_ℂ).re *
        fderiv ℝ psi x (Pi.single (2 : Fin 3) 1) +
      ∑ j : Fin 2,
        (⟪beta (Ctan j.castSucc (w x)), w x⟫_ℂ).re *
          fderiv ℝ psi x (Pi.single j.castSucc 1)
  let J : X3 → ℝ := fun x =>
    ((2 / x 2) * (‖w x‖ ^ 2 + ((1 : ℝ) / 9) *
      ‖alpha (alpha (w x)) - w x‖ ^ 2) +
      2 * (⟪beta (-(G 2 (F x))), w x⟫_ℂ).re) * psi x
  obtain ⟨hL_int, hJ_int, hLJ_eq⟩ : Integrable L muX ∧ Integrable J muX ∧
      (∫ x : X3, L x ∂muX) = -(∫ x : X3, J x ∂muX) :=
    Input2OrdinaryAdjointCurrent172.ordinary_adjoint_current_weak
      d hs u K hK hu lo hi hlo hlh rho hrho hrhob hrhopos hplateau
      chi hchi hc hpos hone hB_chi psi hpsi_c1 hpsi_cs hpsi_sub
  have halpha0 : alpha 0 = 0 := by
    have h0 := Input2OrdinaryModelCurrent141.alphaC_sub 0 0
    rw [sub_self, sub_self] at h0
    exact h0
  have hw_of_u0 : ∀ x : X3, u0 x = 0 → w x = 0 := by
    intro x hx0
    show Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x)) (u0 x) = 0
    rw [hx0]
    exact Input2OrdinaryActionConjugation143.Rc_zero (c x) (-(s x))
  have hq_of_w0 : ∀ x : X3, w x = 0 → q x = 0 := by
    intro x hwx
    show (⟪beta (w x), w x⟫_ℂ).re = 0
    rw [hwx, inner_zero_right, Complex.zero_re]
  have hL_of_w0 : ∀ x : X3, w x = 0 → L x = 0 := by
    intro x hwx
    dsimp only [L]
    rw [hwx, Fin.sum_univ_two]
    simp only [inner_zero_right, Complex.zero_re, zero_mul, add_zero]
  have hSforce_of_w0 : ∀ x : X3, w x = 0 → Sforce x = 0 := by
    intro x hwx
    dsimp only [Sforce]
    rw [hwx, halpha0, halpha0, sub_self, norm_zero, inner_zero_right, Complex.zero_re]
    ring
  have hL_ae : L =ᵐ[muX] (fun x : X3 => deriv phi (x 2) * q x) := by
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · obtain ⟨_, hfd2, hfd_tan⟩ := hpsi_K x hxK
      dsimp only [L, q]
      rw [hfd2, Fin.sum_univ_two, hfd_tan 0, hfd_tan 1]
      ring
    · have hw0 : w x = 0 := hw_of_u0 x (hx hxK)
      change L x = deriv phi (x 2) * q x
      rw [hL_of_w0 x hw0, hq_of_w0 x hw0, mul_zero]
  have hJ_ae : J =ᵐ[muX] (fun x : X3 => phi (x 2) * Sforce x) := by
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · have hpsi_eq : psi x = phi (x 2) := (hpsi_K x hxK).1
      change Sforce x * psi x = phi (x 2) * Sforce x
      rw [hpsi_eq, mul_comm]
    · have hw0 : w x = 0 := hw_of_u0 x (hx hxK)
      change Sforce x * psi x = phi (x 2) * Sforce x
      rw [hSforce_of_w0 x hw0, zero_mul, mul_zero]
  have hq_int_muX : Integrable (fun x : X3 => deriv phi (x 2) * q x) muX :=
    hL_int.congr hL_ae
  have hS_int_muX : Integrable (fun x : X3 => phi (x 2) * Sforce x) muX :=
    hJ_int.congr hJ_ae
  have hphi_zero_ge : ∀ x : X3, x ∉ {x : X3 | x 2 < h} → phi (x 2) = 0 := by
    intro x hx
    have hnot : x 2 ∉ tsupport phi := fun ht => hx (hphi_sub ht).2
    exact image_eq_zero_of_nmem_tsupport hnot
  have hdphi_zero_ge : ∀ x : X3, x ∉ {x : X3 | x 2 < h} → deriv phi (x 2) = 0 := by
    intro x hx
    have hnot : x 2 ∉ tsupport phi := fun ht => hx (hphi_sub ht).2
    exact ((not_mem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq).trans (deriv_const (x 2) (0 : ℝ))
  have hq_nu_eq : (∫ x : X3, deriv phi (x 2) * q x ∂nu) =
      ∫ x : X3, deriv phi (x 2) * q x ∂muX := by
    show (∫ x : X3 in {x : X3 | x 2 < h}, deriv phi (x 2) * q x ∂muX) =
      ∫ x : X3, deriv phi (x 2) * q x ∂muX
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
    rw [hdphi_zero_ge x hx, zero_mul]
  have hS_nu_eq : (∫ x : X3, phi (x 2) * Sforce x ∂nu) =
      ∫ x : X3, phi (x 2) * Sforce x ∂muX := by
    show (∫ x : X3 in {x : X3 | x 2 < h}, phi (x 2) * Sforce x ∂muX) =
      ∫ x : X3, phi (x 2) * Sforce x ∂muX
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
    rw [hphi_zero_ge x hx, zero_mul]
  refine ⟨hq_int_muX.restrict, hS_int_muX.restrict, ?_⟩
  rw [hq_nu_eq, hS_nu_eq, ← integral_congr_ae hL_ae, ← integral_congr_ae hJ_ae, hLJ_eq]
end Input2OrdinaryHeightCurrent182
