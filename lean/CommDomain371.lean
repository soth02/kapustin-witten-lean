import CommIntegral368

set_option autoImplicit false
noncomputable section
open scoped ContDiff InnerProductSpace
namespace KWCommDomain371
open MeasureTheory KWSeamm280 KWSzaHtail258 KWHx612 KWPairPrincipal314

noncomputable def principalLinear (j : Fin 3) : CValue →ₗ[ℂ] CValue where
  toFun := principal j
  map_add' := KWLeibSmul359.principal_add j
  map_smul' := KWLeibSmul359.principal_smul j

noncomputable def principalCLM (j : Fin 3) : CValue →L[ℂ] CValue :=
  (principalLinear j).toContinuousLinearMap

theorem bounded_smul_memLp (c : X3 → ℝ) (hc : Continuous c)
    (C : ℝ) (hC : ∀ x, |c x| ≤ C) (f : Carrier muX) :
    MemLp (fun x => (c x : ℂ) • (f : X3 → CValue) x) 2 muX := by
  apply (Lp.memLp f).of_le_mul (c := C)
    ((Complex.continuous_ofReal.comp hc).aestronglyMeasurable.smul
      (Lp.memLp f).aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => by
    rw [norm_smul]
    simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hC x) (norm_nonneg ((f : X3 → CValue) x)))

theorem comm_domain (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (χ : X3 → ℝ)
    (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∃ C : ℝ, ∀ x, |χ x| ≤ C ∧
      ∀ j : Fin 3, |fderiv ℝ χ x (Pi.single j 1)| ≤ C)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain) :
    ∃ y : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain,
      ((y : Carrier muX) : X3 → CValue) =ᵐ[muX]
        (fun x => ((χ x : ℝ) : ℂ) • ((u : Carrier muX) : X3 → CValue) x) ∧
      ((LinearPMap.adjoint (KWHx644.T_d d hs) y : Carrier muX) : X3 → CValue)
        =ᵐ[muX] (fun x => ((χ x : ℝ) : ℂ) •
          ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue) x +
          ∑ j : Fin 3, ((fderiv ℝ χ x (Pi.single j 1) : ℝ) : ℂ) •
            principal j (((u : Carrier muX) : X3 → CValue) x)) := by
  classical
  obtain ⟨C, hC⟩ := hχb
  let af : X3 → CValue := fun x => (χ x : ℂ) • ((u : Carrier muX) : X3 → CValue) x
  let bf : X3 → CValue := fun x => (χ x : ℂ) •
    ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue) x +
    ∑ j : Fin 3, (fderiv ℝ χ x (Pi.single j 1) : ℂ) •
      principal j (((u : Carrier muX) : X3 → CValue) x)
  have ha : MemLp af 2 muX :=
    bounded_smul_memLp χ hχ.continuous C (fun x => (hC x).1) u
  have hj (j : Fin 3) : MemLp (fun x =>
      (fderiv ℝ χ x (Pi.single j 1) : ℂ) •
        principal j (((u : Carrier muX) : X3 → CValue) x)) 2 muX := by
    have hc : Continuous (fun x => fderiv ℝ χ x (Pi.single j 1)) :=
      (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hm := bounded_smul_memLp _ hc C (fun x => (hC x).2 j)
      ((principalCLM j).compLp (u : Carrier muX))
    apply hm.ae_eq
    filter_upwards [(principalCLM j).coeFn_compLp (u : Carrier muX)] with x hx
    exact congrArg (fun z : CValue => (fderiv ℝ χ x (Pi.single j 1) : ℂ) • z) hx
  have hb : MemLp bf 2 muX :=
    (bounded_smul_memLp χ hχ.continuous C (fun x => (hC x).1)
      (LinearPMap.adjoint (KWHx644.T_d d hs) u)).add
        (memLp_finset_sum Finset.univ (fun j _ => hj j))
  let a : Carrier muX := ha.toLp af
  let b : Carrier muX := hb.toLp bf
  have hap : (a : X3 → CValue) =ᵐ[muX] af := ha.coeFn_toLp
  have hbp : (b : X3 → CValue) =ᵐ[muX] bf := hb.coeFn_toLp
  have hp (v : testSpace) :
      ⟪KWHx644.T_d d hs (KWHx644.testEquiv v), a⟫_ℂ =
        ⟪(KWHx644.testEquiv v : Carrier muX), b⟫_ℂ := by
    rw [KWCommRep360.action_inner_rep, KWCommRep360.test_inner_rep]
    calc
      _ = ∫ x, ⟪KWHx608.action603 d v.val x, af x⟫_ℂ ∂muX := by
        apply integral_congr_ae
        filter_upwards [hap] with x hx
        rw [hx]
      _ = ∫ x, ⟪v.val x, bf x⟫_ℂ ∂muX :=
        KWCommIntegral368.comm_integral d hs χ hχ v u
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hbp] with x hx
        rw [hx]
  have hpair (v : (KWHx644.T_d d hs).domain) :
      ⟪b, (v : Carrier muX)⟫_ℂ = ⟪a, KWHx644.T_d d hs v⟫_ℂ := by
    have hv := hp (KWHx644.testEquiv.symm v)
    rw [KWHx644.testEquiv.apply_symm_apply] at hv
    simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) hv).symm
  have hadom : a ∈ (LinearPMap.adjoint (KWHx644.T_d d hs)).domain :=
    LinearPMap.mem_adjoint_domain_of_exists a ⟨b, hpair⟩
  let y : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain := ⟨a, hadom⟩
  have hy : LinearPMap.adjoint (KWHx644.T_d d hs) y = b :=
    LinearPMap.adjoint_apply_eq (KWHx644.T_d_dense d hs) y hpair
  exact ⟨y, hap, by rw [hy]; exact hbp⟩

end KWCommDomain371
