import Input2UnrestrictedKnotPolar
open MeasureTheory Set KWSzaHtail258 KWSeamm280 Input2PolarTensorCore946
open Input2PolarNullTransport925
open scoped ContDiff ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace Input2KnotRecovery

noncomputable def sourceMeasure : Measure (ℝ×Sphere3) := (volume : Measure ℝ).prod sigma
noncomputable def tensorProfile (rho : ℝ) (a : Euc3→Cflat) (phi : ℝ→ℂ) : ℝ×Sphere3→CValue := fun p =>
    if 0 < p.1 ∧ p.1 < rho then
      phi p.1 • pack (a (p.2 : Euc3)) else 0
noncomputable def actionProfile (d : KWTargetApproximation.Data) (c rho : ℝ)
    (a : Euc3→Cflat) (phi : ℝ→ℂ) : ℝ×Sphere3→CValue := fun p =>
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

theorem profile_smul (c ρ : ℝ) (hρ : 0<ρ) (s : ℂ) (u : Carrier muX) :
    profile c ρ ((s • u : Carrier muX):X3→CValue) =ᵐ[sourceMeasure]
      (fun p=>s • profile c ρ (u:X3→CValue) p) := by
  apply (profile_congr c ρ hρ _ _ (Lp.coeFn_smul s u)).trans
  apply Filter.Eventually.of_forall
  intro p
  simp only [profile,Pi.smul_apply]
  split_ifs
  · exact smul_comm _ _ _
  · exact (smul_zero _).symm

/-- Both knots and every positive radius, directly on the original physical defect and its
rescaled radial profile. The complex unit on the right has the sign dictated by the
conjugate-first inner product and by T† u = +i u. -/
theorem defect_polar (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (Input2ActualDomain.core d hs.1).adjoint.domain)
    (he : (Input2ActualDomain.core d hs.1).adjoint u=Complex.I • (u:Carrier muX))
    (k : Fin 2) (rho : ℝ) (hr : 0<rho) (a : Euc3→Cflat) (ha : ContDiff ℝ ∞ a)
    (phi : ℝ→ℂ) (hp : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) (hR : tsupport phi ⊆Ioo 0 rho)
    (hA : tsupport (fun n : Sphere3=>a (n:Euc3))⊆{n : Sphere3|0<(n:Euc3) 2}) :
    let c := KWTargetApproximation.center d k
    let U := profile c rho ((u:Carrier muX):X3→CValue)
    let D := fun p=>⟪actionProfile d c rho a phi p,U p⟫_ℂ
    let F := fun p=>⟪tensorProfile rho a phi p,U p⟫_ℂ
    Integrable D sourceMeasure ∧ Integrable F sourceMeasure ∧
      (∫ p,D p ∂sourceMeasure)=Complex.I*(∫ p,F p ∂sourceMeasure) := by
  intro c U D F
  have h := unrestricted d hs.1 c rho hr a ha phi hp hc hR hA u
  have hU := profile_smul c rho hr Complex.I (u:Carrier muX)
  let F' := fun p=>⟪tensorProfile rho a phi p,profile c rho
      (((Input2ActualDomain.core d hs.1).adjoint u:Carrier muX):X3→CValue) p⟫_ℂ
  have eq : F'=ᵐ[sourceMeasure] fun p=>Complex.I*F p := by
    dsimp only [F'];rw [he]
    filter_upwards [hU] with p h
    rw [h,inner_smul_right]
  have hin : Integrable F' sourceMeasure := h.2.1
  have hfin : Integrable F sourceMeasure := by
    have e : (fun p=>Complex.I⁻¹*(Complex.I*F p))=F := by funext p;rw [←mul_assoc,inv_mul_cancel₀ Complex.I_ne_zero,one_mul]
    rw [←e]
    exact (hin.congr eq).const_mul _
  have hh : (∫ p,D p ∂sourceMeasure)=∫ p,F' p ∂sourceMeasure := h.2.2.1
  exact ⟨h.1,hfin,hh.trans ((integral_congr_ae eq).trans (integral_const_mul ..))⟩

end Input2KnotRecovery
