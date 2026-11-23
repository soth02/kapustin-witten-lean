import Input2LowQFam624
import Input2LowAVFam624
import Input2AngularExteriorPointwise
import Input2FormCertificate555

set_option autoImplicit false
open MeasureTheory Input2FormCertificate555
open scoped ContDiff InnerProductSpace BigOperators
namespace Input2AngularExteriorIntegrated

theorem exterior_integrated (k : ℝ) (hk : k ≤ -1 ∨ 2 ≤ k) :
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
  obtain ⟨Q,Q',hq,hqp,hQ',hQd,hQs⟩ := Input2LowQFam624.low_fam_Q k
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
    rw [ha, hv, hq, hqp]
    exact Input2AngularForm.pointwise_exterior k b hk hb (ψ b) (deriv ψ b)
  exact integral_step (fun b => ‖ψ b‖ ^ 2)
    (fun b => 2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re + (⟪ψ b, Q' b (ψ b)⟫_ℂ).re)
    (fun b => ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2) c iψ iG iL hG0 hpt

end Input2AngularExteriorIntegrated
