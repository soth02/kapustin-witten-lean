import Input2InteriorZeroExtensionL2060
import Input2InteriorPrincipalWeakEquation060
import Input2InteriorPrincipalConvolution065
import Input2ConvolutionSmoothProbe485
import ActionDecomposition336
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Pointwise ComplexInnerProductSpace
namespace Input2ActualMollifiedAction066
open KWSeamm280 KWSzaHtail258

theorem mollified_actual_action (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : X3 | 0 < x 2})
    (hu : ∀ᵐ x ∂muX, x ∉ K →
      ((u : Carrier muX) : X3 → CValue) x = 0)
    (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoc : HasCompactSupport rho)
    (hpos : K + tsupport rho ⊆ {x : X3 | 0 < x 2})
    (x : X3) :
    let Omega : Set X3 := {q : X3 | 0 < q 2}
    let u0 : X3 → CValue := Omega.indicator
      ((u : Carrier muX) : X3 → CValue)
    let f0 : X3 → CValue := Omega.indicator
      ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) : X3 → CValue)
    let w0 : X3 → CValue := Omega.indicator
      (fun q => KWPairConsumer330.potential d q
        (((u : Carrier muX) : X3 → CValue) q))
    let v : X3 → CValue :=
      fun q => ∫ y, rho y • u0 (q - y) ∂(volume : Measure X3)
    KWHx608.action603 d v x =
      (∫ y, rho y • f0 (x - y) ∂(volume : Measure X3)) +
        (KWPairConsumer330.potential d x (v x) -
          ∫ y, rho y • w0 (x - y) ∂(volume : Measure X3)) := by
  intro Omega u0 f0 w0 v
  have hOm : MeasurableSet Omega :=
    Input2InteriorZeroExtensionL2060.omega_open.measurableSet
  -- Full-volume L2 memberships of the three zero extensions (accepted 503).
  have hg : MemLp u0 2 (volume : Measure X3) :=
    Input2InteriorZeroExtensionL2060.zero_extend_memLp (u : Carrier muX)
  have hf : MemLp f0 2 (volume : Measure X3) :=
    Input2InteriorZeroExtensionL2060.zero_extend_memLp
      (LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX)
  have hw : MemLp w0 2 (volume : Measure X3) :=
    Input2InteriorZeroExtensionL2060.zero_extended_potential_memLp
      d hs (u : Carrier muX) K hK hKpos hu
  have hh : MemLp (fun q => f0 q - w0 q) 2 (volume : Measure X3) := hf.sub hw
  -- Essential support transfer from muX = volume.restrict Omega to volume.
  have hu0K : ∀ᵐ q ∂(volume : Measure X3), q ∉ K → u0 q = 0 := by
    have hu' : ∀ᵐ q ∂(volume : Measure X3), q ∈ Omega →
        q ∉ K → ((u : Carrier muX) : X3 → CValue) q = 0 := by
      -- muX is definitionally volume.restrict Omega (Seamm280:27).
      exact (ae_restrict_iff' (μ := (volume : Measure X3)) hOm).mp hu
    filter_upwards [hu'] with q hq hqK
    by_cases hqO : q ∈ Omega
    · simp only [u0, Set.indicator_of_mem hqO]
      exact hq hqO hqK
    · simp only [u0, Set.indicator_of_not_mem hqO]
  -- Principal part of the mollified field (accepted 526 with accepted 532).
  have hconv := Input2InteriorPrincipalConvolution065.convolution_of_weak_principal
    u0 (fun q => f0 q - w0 q) hg hh K hK hu0K
    (fun phi hphi hphic =>
      Input2InteriorPrincipalWeakEquation060.zero_extension_weak_principal
        d hs u K hK hKpos hu phi hphi hphic)
    rho hrho hrhoc hpos x
  -- Every-x integrability of both convolution integrands (accepted 485).
  have hIf : Integrable (fun y => rho y • f0 (x - y)) (volume : Measure X3) := by
    simpa only [ContinuousLinearMap.lsmul_apply] using
      Input2ConvolutionSmoothProbe485.existsAt f0 hf rho hrho hrhoc x
  have hIw : Integrable (fun y => rho y • w0 (x - y)) (volume : Measure X3) := by
    simpa only [ContinuousLinearMap.lsmul_apply] using
      Input2ConvolutionSmoothProbe485.existsAt w0 hw rho hrho hrhoc x
  have hsplit : (∫ y, rho y • (f0 (x - y) - w0 (x - y)) ∂(volume : Measure X3)) =
      (∫ y, rho y • f0 (x - y) ∂(volume : Measure X3)) -
        ∫ y, rho y • w0 (x - y) ∂(volume : Measure X3) := by
    simp_rw [smul_sub]
    exact integral_sub hIf hIw
  have hprin : (∑ j : Fin 3,
      KWPairPrincipal314.principal j (KWPair336.delta j v x)) =
      (∫ y, rho y • f0 (x - y) ∂(volume : Measure X3)) -
        ∫ y, rho y • w0 (x - y) ∂(volume : Measure X3) := by
    rw [← hsplit]
    exact hconv
  -- Literal action decomposition (accepted 336) and regrouping.
  rw [KWPair336.action_decomposition, hprin]
  abel

end Input2ActualMollifiedAction066
