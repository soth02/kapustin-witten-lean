import Input1CompletedFrameProduct041
import Input1HiggsPairing028
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 KWKerRealISpec721 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1WeakAngular042

noncomputable def higgsTest (eta : Core) (i : Fin 3) : Sphere → V :=
  fun p => (![rho1, rho2, rho3] i) (higgsAction (UinvCore eta) p i)
theorem higgsTest_continuous (eta : Core) (i : Fin 3) : Continuous (higgsTest eta i) :=
  ((![rho1, rho2, rho3] i).continuous).comp (higgsAction_continuous (UinvCore eta) i)

theorem pointwise_testing (xi eta : Core) (p : Sphere) :
    ⟪Omega xi p, eta.val p⟫_ℝ =
      ⟪nablaS (UinvCore xi) p 2, eta.val p⟫_ℝ -
      ⟪nablaS (UinvCore xi) p 0, gamma1 (eta.val p)⟫_ℝ -
      ⟪nablaS (UinvCore xi) p 1, gamma2 (eta.val p)⟫_ℝ +
      ∑ i : Fin 3, ⟪xi.val p, higgsTest eta i p⟫_ℝ := by
  have h1 := Input1FrameAlgebra027.gamma_skew 0 (nablaS (UinvCore xi) p 0) (eta.val p)
  have h2 := Input1FrameAlgebra027.gamma_skew 1 (nablaS (UinvCore xi) p 1) (eta.val p)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
  have hr0 : ⟪rho1 (higgsAction (UinvCore xi) p 0), eta.val p⟫_ℝ = ⟪xi.val p, higgsTest eta 0 p⟫_ℝ := Input1HiggsPairing028.higgs_pairing xi eta 0 p
  have hr1 : ⟪rho2 (higgsAction (UinvCore xi) p 1), eta.val p⟫_ℝ = ⟪xi.val p, higgsTest eta 1 p⟫_ℝ := Input1HiggsPairing028.higgs_pairing xi eta 1 p
  have hr2 : ⟪rho3 (higgsAction (UinvCore xi) p 2), eta.val p⟫_ℝ = ⟪xi.val p, higgsTest eta 2 p⟫_ℝ := Input1HiggsPairing028.higgs_pairing xi eta 2 p
  simp only [Omega, angularOriginal, inner_add_left, h1, h2, hr0, hr1, hr2, Fin.sum_univ_three]
  ring

theorem core_testing (xi eta : Core) :
    ⟪omegaL2 xi, coreL2 eta⟫_ℝ =
      ⟪derivativeL2 (UinvCore xi) 2, coreL2 eta⟫_ℝ -
      ⟪derivativeL2 (UinvCore xi) 0,
        continuousL2 (fun p => gamma1 (eta.val p)) (gamma1.continuous.comp (core_continuous eta))⟫_ℝ -
      ⟪derivativeL2 (UinvCore xi) 1,
        continuousL2 (fun p => gamma2 (eta.val p)) (gamma2.continuous.comp (core_continuous eta))⟫_ℝ +
      ∑ i : Fin 3, ⟪coreL2 xi, continuousL2 (higgsTest eta i) (higgsTest_continuous eta i)⟫_ℝ := by
  have hd (j : Fin 3) (f : Sphere → V) (hf : Continuous f) :
      Integrable (fun p => ⟪nablaS (UinvCore xi) p j, f p⟫_ℝ) area :=
    ((nablaS_continuous _ _).inner hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh (i : Fin 3) : Integrable (fun p => ⟪xi.val p, higgsTest eta i p⟫_ℝ) area :=
    (Input1HiggsPairing028.higgs_pairing_integrable xi eta i).2
  have ha : Integrable (fun p => ⟪nablaS (UinvCore xi) p 2, eta.val p⟫_ℝ) area := hd 2 _ (core_continuous eta)
  have hb : Integrable (fun p => ⟪nablaS (UinvCore xi) p 0, gamma1 (eta.val p)⟫_ℝ) area := hd 0 _ (gamma1.continuous.comp (core_continuous eta))
  have hc : Integrable (fun p => ⟪nablaS (UinvCore xi) p 1, gamma2 (eta.val p)⟫_ℝ) area := hd 1 _ (gamma2.continuous.comp (core_continuous eta))
  have hab := integral_sub ha hb
  have habc := integral_sub (ha.sub hb) hc
  have habcd := integral_add ((ha.sub hb).sub hc) (integrable_finset_sum Finset.univ (fun i _ => hh i))
  simp only [Pi.sub_apply, Pi.add_apply] at hab habc habcd
  simp only [omegaL2, coreL2, derivativeL2, continuousL2_inner]
  rw [← integral_finset_sum _ (fun i _ => hh i),
    ← hab, ← habc, ← habcd]
  exact integral_congr_ae (Filter.Eventually.of_forall (pointwise_testing xi eta))

theorem sourceOmega_continuous : Continuous sourceOmega735 := by
  have h := Input1AngularBounds034.angular_bounds
  have he : sourceOmega735 = fun z => KWKerRealISpecOmegaExtend726.omegaExtension h (sourceEquiv h z) :=
    funext fun z => (sourceOmega_commutes h z).trans
      (KWKerRealISpecOmegaExtend726.Omega2_eq_extension h _)
  rw [he]
  exact (KWKerRealISpecOmegaExtend726.omegaExtension h).continuous.comp (sourceEquiv h).continuous

theorem sourceOmega_core (xi : Core) : sourceOmega735 (sourceEmbed xi) = omegaL2 xi := by
  rw [sourceOmega_commutes Input1AngularBounds034.angular_bounds,
    sourceEquiv_core, KWKerRealISpecOmegaExtend726.Omega2_eq_extension Input1AngularBounds034.angular_bounds,
    KWKerRealISpecOmegaExtend726.omegaExtension_core]

theorem completed_angular_testing (z : SourceHS735) (eta : Core) :
    ⟪sourceOmega735 z, coreL2 eta⟫_ℝ =
      ⟪(Input1CompletedFrame039.completedFrame z).val 2, coreL2 eta⟫_ℝ -
      ⟪(Input1CompletedFrame039.completedFrame z).val 0,
        continuousL2 (fun p : Sphere => gamma1 (eta.val p))
          (gamma1.continuous.comp (core_continuous eta))⟫_ℝ -
      ⟪(Input1CompletedFrame039.completedFrame z).val 1,
        continuousL2 (fun p : Sphere => gamma2 (eta.val p))
          (gamma2.continuous.comp (core_continuous eta))⟫_ℝ +
      Finset.sum Finset.univ (fun i : Fin 3 => ⟪sourceInclusion735 z,
        continuousL2
          (fun p : Sphere => (![rho1, rho2, rho3] i)
            (higgsAction (UinvCore eta) p i))
          (((![rho1, rho2, rho3] i).continuous).comp
            (higgsAction_continuous (UinvCore eta) i))⟫_ℝ) := by
  have hv (j : Fin 3) : Continuous (fun z : SourceHS735 => (Input1CompletedFrame039.completedFrame z).val j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => KWKerRealDomain722.LS) j).continuous.comp
      continuous_subtype_val).comp Input1CompletedFrame039.completedFrame.continuous
  refine sourceEmbed_dense.induction_on z ?_ ?_
  · simp only [Fin.sum_univ_three]
    exact isClosed_eq (sourceOmega_continuous.inner continuous_const)
      ((((hv 2).inner continuous_const).sub ((hv 0).inner continuous_const)).sub
        ((hv 1).inner continuous_const) |>.add
        (((Input1WeakDerivative038.sourceInclusion_continuous.inner continuous_const).add
          (Input1WeakDerivative038.sourceInclusion_continuous.inner continuous_const)).add
          (Input1WeakDerivative038.sourceInclusion_continuous.inner continuous_const)))
  · intro xi
    rw [sourceOmega_core, Input1CompletedFrame039.completedFrame_core,
      sourceInclusion_core Input1AngularBounds034.angular_bounds]
    simp only [show ∀ j : Fin 3, (sourceEmbed (UinvCore xi)).val j = derivativeL2 (UinvCore xi) j from energyJet_apply _]
    exact core_testing xi eta
end Input1WeakAngular042
