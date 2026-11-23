import Input2AngularExtensionIndependence272
import Mathlib.Topology.Algebra.Support
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators
namespace Input2AngularPrincipalSupport280

theorem retraction_eventuallyEq_zero_of_not_mem_tsupport
    (omega : Sphere3)
    (f : Euc3 → CValue)
    (h_not_mem : omega ∉ tsupport (fun eta : Sphere3 => f (eta : Euc3))) :
    (fun y : KWSeamm280.X3 => f (direction 0 y)) =ᶠ[nhds (polarMap 0 (1, omega))]
      (fun _ : KWSeamm280.X3 => (0 : CValue)) := by
  have hev_sph : ∀ᶠ eta : Sphere3 in nhds omega, f (eta : Euc3) = 0 := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h_not_mem] with eta heta
    exact heta
  obtain ⟨U, hU_nhds, hU_sub⟩ :=
    (mem_nhds_subtype Sphere3 omega {eta : Sphere3 | f (eta : Euc3) = 0}).mp hev_sph
  have hU_dir : ∀ᶠ z : Euc3 in nhds (direction 0 (polarMap 0 (1, omega))), z ∈ U := by
    rw [Input2AngularExtensionIndependence272.direction_polarMap_unit omega]
    exact hU_nhds
  have hev_U : ∀ᶠ y : KWSeamm280.X3 in nhds (polarMap 0 (1, omega)), direction 0 y ∈ U :=
    (Input2AngularExtensionIndependence272.hasFDerivAt_direction_polarMap_unit omega).continuousAt.tendsto.eventually
      hU_dir
  have hev_ne : ∀ᶠ y : KWSeamm280.X3 in nhds (polarMap 0 (1, omega)), y ≠ center 0 :=
    isOpen_compl_singleton.mem_nhds
      (Input2AngularExtensionIndependence272.polarMap_unit_ne_center omega)
  filter_upwards [hev_ne, hev_U] with y hy hdirU
  let eta : Sphere3 := ⟨direction 0 y, direction_mem_sphere hy⟩
  have heta : eta ∈ Subtype.val ⁻¹' U := hdirU
  exact hU_sub heta

theorem fderiv_comp_direction_eq_zero_of_not_mem_tsupport
    (omega : Sphere3)
    (f : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (h_not_mem : omega ∉ tsupport (fun eta : Sphere3 => f (eta : Euc3))) :
    (fderiv ℝ f (omega : Euc3)).comp
      (Input2PolarTensorDerivative957.directionFDeriv 0 (polarMap 0 (1, omega))) = 0 := by
  have hf_dir : HasFDerivAt f (fderiv ℝ f (omega : Euc3))
      (direction 0 (polarMap 0 (1, omega))) := by
    rw [Input2AngularExtensionIndependence272.direction_polarMap_unit omega]
    exact hf.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : KWSeamm280.X3 => f (direction 0 y))
      ((fderiv ℝ f (omega : Euc3)).comp
        (Input2PolarTensorDerivative957.directionFDeriv 0 (polarMap 0 (1, omega))))
      (polarMap 0 (1, omega)) :=
    hf_dir.comp (polarMap 0 (1, omega))
      (Input2AngularExtensionIndependence272.hasFDerivAt_direction_polarMap_unit omega)
  have hcomp_zero : HasFDerivAt (fun y : KWSeamm280.X3 => f (direction 0 y))
      (0 : KWSeamm280.X3 →L[ℝ] CValue) (polarMap 0 (1, omega)) :=
    (hasFDerivAt_const (0 : CValue) (polarMap 0 (1, omega))).congr_of_eventuallyEq
      (retraction_eventuallyEq_zero_of_not_mem_tsupport omega f h_not_mem)
  exact hcomp.fderiv.symm.trans hcomp_zero.fderiv

theorem fderiv_tangential_direction_eq_zero_of_not_mem_tsupport
    (omega : Sphere3)
    (f : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (h_not_mem : omega ∉ tsupport (fun eta : Sphere3 => f (eta : Euc3)))
    (j : Fin 3) :
    fderiv ℝ f (omega : Euc3)
      (((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
        ((omega : Euc3) j) • (omega : Euc3)) = 0 := by
  have hcomp := fderiv_comp_direction_eq_zero_of_not_mem_tsupport omega f hf h_not_mem
  have hj := congrArg (fun L : KWSeamm280.X3 →L[ℝ] CValue => L (Pi.single j 1)) hcomp
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    Input2AngularExtensionIndependence272.directionFDeriv_polarMap_unit_apply_single omega j] using hj

theorem fderiv_single_eq_normal_smul_of_not_mem_tsupport
    (omega : Sphere3)
    (f : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (h_not_mem : omega ∉ tsupport (fun eta : Sphere3 => f (eta : Euc3)))
    (j : Fin 3) :
    fderiv ℝ f (omega : Euc3)
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) =
      ((omega : Euc3) j) •
        fderiv ℝ f (omega : Euc3) (omega : Euc3) := by
  have htan := fderiv_tangential_direction_eq_zero_of_not_mem_tsupport omega f hf h_not_mem j
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at htan
  exact sub_eq_zero.mp htan

theorem sum_tangentialC_fderiv_eq_zero_of_not_mem_tsupport
    (omega : Sphere3)
    (f : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (h_not_mem : omega ∉ tsupport (fun eta : Sphere3 => f (eta : Euc3))) :
    (∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
        (fderiv ℝ f (omega : Euc3)
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) = 0 := by
  have hsum :
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
          (fderiv ℝ f (omega : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
      (∑ j : Fin 3,
        ((omega : Euc3) j : ℂ) •
          Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
            (fderiv ℝ f (omega : Euc3) (omega : Euc3))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_single_eq_normal_smul_of_not_mem_tsupport omega f hf h_not_mem j,
      Input2AngularExtensionIndependence272.real_smul_eq_complex_smul,
      Input2ActualAngularPrincipal268.tangentialC_smul]
  rw [hsum]
  exact Input2ActualAngularPrincipal268.tangential_sum_zero omega
    (fderiv ℝ f (omega : Euc3) (omega : Euc3))

theorem support_angular_principal_subset_tsupport
    (f : Euc3 → CValue)
    (hf : ∀ omega : Sphere3, DifferentiableAt ℝ f (omega : Euc3)) :
    Function.support (fun omega : Sphere3 =>
      ∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
          (fderiv ℝ f (omega : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              (Pi.single j 1)))) ⊆
      tsupport (fun omega : Sphere3 => f (omega : Euc3)) := by
  intro omega homega
  rw [Function.mem_support] at homega
  by_contra h_not_mem
  exact homega (sum_tangentialC_fderiv_eq_zero_of_not_mem_tsupport omega f (hf omega) h_not_mem)

theorem angular_principal_tsupport_subset
    (f : Euc3 → CValue)
    (hf : ∀ omega : Sphere3, DifferentiableAt ℝ f (omega : Euc3)) :
    tsupport (fun omega : Sphere3 =>
      ∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
          (fderiv ℝ f (omega : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
              (Pi.single j 1)))) ⊆
      tsupport (fun omega : Sphere3 => f (omega : Euc3)) :=
  closure_minimal (support_angular_principal_subset_tsupport f hf)
    (isClosed_tsupport (fun omega : Sphere3 => f (omega : Euc3)))

end Input2AngularPrincipalSupport280
