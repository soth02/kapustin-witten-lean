import ISpecSourceCompletion735
import Input1AngularBounds034
import Input1CoreIBP021
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWKerRealISpec721 KWISpecSourceCompletion735
open KWISpecJetClosable730
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1WeakDerivative038

open MeasureTheory

/-- Core case, from the genuine paired upper IBP of 1485 (actual measure
`area = roundArea.restrict upper`, actual `nablaS`, original bracket).
No `IBPLaw` hypothesis: the `+ 2 * p_j` correction is the right side of
`core_pairing_ibp_upper`, and `curvatureTest eta j` is the continuous L2 class
of `p ↦ (2 * p.val j) • eta.val p`. -/
theorem core_inner_ibp (xi eta : Core) (j : Fin 3) :
    ⟪derivativeL2 xi j, coreL2 eta⟫_ℝ =
      -⟪coreL2 xi, derivativeL2 eta j⟫_ℝ + ⟪coreL2 xi, curvatureTest eta j⟫_ℝ := by
  obtain ⟨-, -, -, he⟩ := Input1CoreIBP021.core_pairing_ibp_upper xi eta j
  have hc : (∫ p : Sphere, ⟪xi.val p, (2 * p.val j) • eta.val p⟫_ℝ ∂area) =
      2 * ∫ p : Sphere, p.val j * ⟪xi.val p, eta.val p⟫_ℝ ∂area := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    rw [real_inner_smul_right]
    ring
  have ha : ⟪derivativeL2 xi j, coreL2 eta⟫_ℝ =
      ∫ p : Sphere, ⟪nablaS xi p j, eta.val p⟫_ℝ ∂area :=
    continuousL2_inner _ _ _ _
  have hb : ⟪coreL2 xi, derivativeL2 eta j⟫_ℝ =
      ∫ p : Sphere, ⟪xi.val p, nablaS eta p j⟫_ℝ ∂area :=
    continuousL2_inner _ _ _ _
  have hd : ⟪coreL2 xi, curvatureTest eta j⟫_ℝ =
      ∫ p : Sphere, ⟪xi.val p, (2 * p.val j) • eta.val p⟫_ℝ ∂area :=
    continuousL2_inner _ _ _ _
  rw [ha, hb, hd, hc]
  linarith

/-- The value selector of 735 is continuous: by the accepted `angular_bounds`
(which is exactly `IAngular`), it equals `iS ∘ sourceEquiv`. -/
theorem sourceInclusion_continuous : Continuous sourceInclusion735 := by
  have h : IAngular := Input1AngularBounds034.angular_bounds
  have e : (fun z => KWKerRealDomain722.iS (sourceEquiv h z)) = sourceInclusion735 :=
    funext fun z => (sourceInclusion_commutes h z).symm
  rw [← e]
  exact KWKerRealDomain722.iS.continuous.comp (sourceEquiv h).continuous

/-- Exact WD038 primary event (STATEMENT.lean telescope, unchanged). -/
theorem source_weak_covariant_derivative
    (z : SourceHS735) (eta : Core) (j : Fin 3) :
    ⟪z.val j, coreL2 eta⟫_ℝ =
      -⟪sourceInclusion735 z, derivativeL2 eta j⟫_ℝ +
        ⟪sourceInclusion735 z, curvatureTest eta j⟫_ℝ := by
  have h : IAngular := Input1AngularBounds034.angular_bounds
  have hS := sourceInclusion_continuous
  have hV : Continuous (fun z : SourceHS735 => z.val j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => KWKerRealDomain722.LS) j).continuous.comp
      continuous_subtype_val
  refine sourceEmbed_dense.induction_on
    (p := fun z : SourceHS735 => ⟪z.val j, coreL2 eta⟫_ℝ =
      -⟪sourceInclusion735 z, derivativeL2 eta j⟫_ℝ +
        ⟪sourceInclusion735 z, curvatureTest eta j⟫_ℝ) z ?_ ?_
  · exact isClosed_eq (hV.inner continuous_const)
      ((hS.inner continuous_const).neg.add (hS.inner continuous_const))
  · intro xi
    have hv : (sourceEmbed xi).val j = derivativeL2 xi j := energyJet_apply xi j
    show ⟪(sourceEmbed xi).val j, coreL2 eta⟫_ℝ =
      -⟪sourceInclusion735 (sourceEmbed xi), derivativeL2 eta j⟫_ℝ +
        ⟪sourceInclusion735 (sourceEmbed xi), curvatureTest eta j⟫_ℝ
    rw [hv, sourceInclusion_core h xi]
    exact core_inner_ibp xi eta j

end Input1WeakDerivative038
