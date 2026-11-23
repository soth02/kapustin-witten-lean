import Input2LowQFam624
import Input2LowAVFam624
import Input2CorrectedAngular
import Input2AngularGauge
import Input2FormCertificate555

set_option autoImplicit false
open MeasureTheory Input2FormCertificate555
open scoped ContDiff InnerProductSpace BigOperators
namespace Input2CorrectedIntegration
open Input2AngularForm Input2CorrectedAngular Input2AngularGauge

private theorem sub_act (A B : M) (x : F) : act (A-B) x = act A x-act B x := by
  apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
  funext i
  change (∑ j, ((A-B) i j : ℂ)*x j) = (∑ j, (A i j : ℂ)*x j) - (∑ j, (B i j : ℂ)*x j)
  simp [Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem corrected_integrated (k : ℝ) (C : Coeff) (hC : ∀ h i j, C h i j = C h j i)
    (hcorr : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ v : Fin 4 → ℝ,
      0 ≤ ∑ i, ∑ j, corrected k b (Real.sqrt (1-b^2)) (Real.sqrt 2) (G C b) (Hp C b) i j * v i * v j) :
    ∃ A V : ℝ → EuclideanSpace ℂ (Fin 4) →L[ℝ] EuclideanSpace ℂ (Fin 4),
      (∀ (b : ℝ) (y : EuclideanSpace ℂ (Fin 4)), A b y = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, (((!![0, 0, -Real.sqrt (1 - b ^ 2), 0;
          0, 0, 0, -Real.sqrt (1 - b ^ 2);
          Real.sqrt (1 - b ^ 2), 0, 0, 0;
          0, Real.sqrt (1 - b ^ 2), 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * y j)) ∧
      (∀ (b : ℝ) (x : EuclideanSpace ℂ (Fin 4)), V b x = (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (fun i => ∑ j : Fin 4, (((!![-k-1, Real.sqrt 2*Real.sqrt (1 - b ^ 2), (k-1)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b;
          Real.sqrt 2*Real.sqrt (1 - b ^ 2), -k, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, k*b/Real.sqrt (1 - b ^ 2);
          (k-2)*b/Real.sqrt (1 - b ^ 2)-Real.sqrt (1 - b ^ 2)/b, Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, k, -Real.sqrt 2*Real.sqrt (1 - b ^ 2);
          Real.sqrt 2*Real.sqrt (1 - b ^ 2)^2/b, (k-1)*b/Real.sqrt (1 - b ^ 2), -Real.sqrt 2*Real.sqrt (1 - b ^ 2), k-1] : Matrix (Fin 4) (Fin 4) ℝ) i j : ℝ) : ℂ) * x j)) ∧
      ∀ ψ : ℝ → EuclideanSpace ℂ (Fin 4), ContDiff ℝ ∞ ψ →
        tsupport ψ ⊆ Set.Ioo (0 : ℝ) 1 →
        (9 / 16 : ℝ) * (∫ b in Set.Ioo (0 : ℝ) 1, ‖ψ b‖ ^ 2) ≤
          ∫ b in Set.Ioo (0 : ℝ) 1, ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2 := by
  obtain ⟨A,V,ha,hv,hA,hV⟩ := Input2LowAVFam624.low_fam_AV k
  obtain ⟨Q0,Qp0,hq,hqp,hp0,hd0,hs0⟩ := Input2LowQFam624.low_fam_Q k
  let ht : Fin 4 → Fin 4 → ℝ → ℝ := fun i j b => (b*(1-b^2))*G C b i j
  let hptab : Fin 4 → Fin 4 → ℝ → ℝ := fun i j b => Hp C b i j
  obtain ⟨H,hH⟩ := Input2B4ShiftGen601.exists_family ht
  obtain ⟨H',hH'⟩ := Input2B4ShiftGen601.exists_family hptab
  let Q := fun b => Q0 b-H b
  let Q' := fun b => Qp0 b-H' b
  have hpd : ContinuousOn H' (Set.Ioo 0 1) :=
    Input2B4ShiftGen601.family_continuousOn _ H' hH' _ (fun i j => (scalar_continuous _ _ _ _).continuousOn)
  have hQ' : ContinuousOn Q' (Set.Ioo 0 1) := hp0.sub hpd
  have hQd : ∀ b ∈ Set.Ioo (0:ℝ) 1, HasDerivAt Q (Q' b) b := fun b hb =>
    (hd0 b hb).sub (Input2B4ShiftGen601.family_hasDerivAt ht hptab H H' hH hH' b
      (fun i j => scalar_derivative _ _ _ _ b))
  have hsh := Input2B4ShiftGen601.family_re_symm ht H hH (by
    intro b i j
    dsimp only [ht,G]
    rw [hC 0 i j,hC 1 i j,hC 2 i j,hC 3 i j])
  have hQs : ∀ b (x y : F), (⟪Q b x,y⟫_ℂ).re = (⟪x,Q b y⟫_ℂ).re := by
    intro b x y
    simp only [Q,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,Complex.sub_re]
    rw [hs0,hsh]
  refine ⟨A,V,ha,hv,?_⟩
  intro ψ hψ hψs
  let c := (9/16 : ℝ)
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := one_le_infty
  have hdiff : Differentiable ℝ ψ := hψ.differentiable h1
  have hψc : Continuous ψ := hψ.continuous
  have hψ'c : Continuous (deriv ψ) := hψ.continuous_deriv h1
  have hψ0 : ∀ b, b ∉ tsupport ψ → ψ b = 0 := fun b hb => image_eq_zero_of_nmem_tsupport hb
  have hψ'0 : ∀ b, b ∉ tsupport ψ → deriv ψ b = 0 := fun b hb => by
    by_contra h
    exact hb (support_deriv_subset h)
  have hQc : ContinuousOn Q (Set.Ioo 0 1) := fun b hb =>
    (hQd b hb).continuousAt.continuousWithinAt
  -- integrability of the three integrands
  have iψ : Integrable (fun b => ‖ψ b‖ ^ 2) :=
    integrable_of_continuousOn_of_eq_zero ψ hψs _ (hψc.norm.pow 2).continuousOn
      (fun b hb => by simp [hψ0 b hb])
  have iL : Integrable (fun b => ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2) :=
    integrable_of_continuousOn_of_eq_zero ψ hψs _
      (((hA.clm_apply hψ'c.continuousOn).add (hV.clm_apply hψc.continuousOn)).norm.pow 2)
      (fun b hb => by simp [hψ0 b hb, hψ'0 b hb])
  have hc1 : ContinuousOn (fun b => ⟪deriv ψ b, Q b (ψ b)⟫_ℂ) (Set.Ioo 0 1) :=
    hψ'c.continuousOn.inner (hQc.clm_apply hψc.continuousOn)
  have hc2 : ContinuousOn (fun b => ⟪ψ b, Q' b (ψ b)⟫_ℂ) (Set.Ioo 0 1) :=
    hψc.continuousOn.inner (hQ'.clm_apply hψc.continuousOn)
  have iG : Integrable (fun b => 2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re +
      (⟪ψ b, Q' b (ψ b)⟫_ℂ).re) :=
    integrable_of_continuousOn_of_eq_zero ψ hψs _
      ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc1)).add
        (Complex.continuous_re.comp_continuousOn hc2))
      (fun b hb => by simp [hψ0 b hb])
  -- the total derivative integrates to zero
  have hgd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => (⟪ψ t, Q t (ψ t)⟫_ℂ).re)
      (2 * (⟪deriv ψ x, Q x (ψ x)⟫_ℂ).re + (⟪ψ x, Q' x (ψ x)⟫_ℂ).re) x :=
    fun x _ => hasDerivAt_total Q Q' hQd hQs ψ hdiff hψs x
  have h0n : (0 : ℝ) ∉ tsupport ψ := fun h => by simpa using hψs h
  have h1n : (1 : ℝ) ∉ tsupport ψ := fun h => by simpa using hψs h
  have hG0 : ∫ b in Set.Ioo (0 : ℝ) 1, (2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re +
      (⟪ψ b, Q' b (ψ b)⟫_ℂ).re) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hgd iG.intervalIntegrable]
    simp [hψ0 0 h0n, hψ0 1 h1n]
  -- the pointwise square-completion inequality
  have hpt : ∀ b ∈ Set.Ioo (0 : ℝ) 1, c * ‖ψ b‖ ^ 2 + (2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re +
      (⟪ψ b, Q' b (ψ b)⟫_ℂ).re) ≤ ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2 := by
    intro b hb
    let r := Real.sqrt (1-b^2)
    let s := Real.sqrt 2
    have h := pointwise k b r s (G C b) (Hp C b) hb.1 (Input2B4ShiftEntries601.rho_pos b hb)
      (Input2B4ShiftEntries601.rho_sq b hb) (Real.sq_sqrt (by norm_num)) (hcorr b hb) (ψ b) (deriv ψ b)
    rw [sub_act,sub_act] at h
    simp only [Q,Q',ContinuousLinearMap.sub_apply]
    rw [ha,hv,hq,hqp,hH,hH']
    exact h
  exact integral_step (fun b => ‖ψ b‖ ^ 2)
    (fun b => 2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re + (⟪ψ b, Q' b (ψ b)⟫_ℂ).re)
    (fun b => ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2) c iψ iG iL hG0 hpt

end Input2CorrectedIntegration
