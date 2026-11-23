import Input2ActualAngularPrincipal268
import Input2PolarTensorDerivative957
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped BigOperators
namespace Input2AngularExtensionIndependence272

theorem polarMap_unit_ne_center (omega : Sphere3) :
    polarMap 0 (1, omega) ≠ center 0 :=
  Input2PolarTensorDerivative957.polarMap_ne_center 0 1 zero_lt_one omega

theorem direction_polarMap_unit (omega : Sphere3) :
    direction 0 (polarMap 0 (1, omega)) = (omega : Euc3) :=
  Input2PolarTensorDerivative957.direction_polarMap 0 1 zero_lt_one omega

theorem hasFDerivAt_direction_polarMap_unit (omega : Sphere3) :
    HasFDerivAt (direction 0)
      (Input2PolarTensorDerivative957.directionFDeriv 0 (polarMap 0 (1, omega)))
      (polarMap 0 (1, omega)) :=
  Input2PolarTensorDerivative957.hasFDerivAt_direction_of_ne_center
    (polarMap_unit_ne_center omega)

theorem directionFDeriv_polarMap_unit_apply_single (omega : Sphere3) (j : Fin 3) :
    Input2PolarTensorDerivative957.directionFDeriv 0 (polarMap 0 (1, omega)) (Pi.single j 1) =
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
        ((omega : Euc3) j) • (omega : Euc3) := by
  rw [Input2PolarTensorDerivative957.directionFDeriv_polarMap_apply_single 0 1 zero_lt_one omega j,
    inv_one, one_smul]

theorem continuousAt_direction_height_polarMap_unit (omega : Sphere3) :
    ContinuousAt (fun y : KWSeamm280.X3 => direction 0 y (2 : Fin 3)) (polarMap 0 (1, omega)) :=
  ((EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt).comp
    (hasFDerivAt_direction_polarMap_unit omega).continuousAt

theorem eventually_direction_pos_height (omega : Sphere3)
    (hb : 0 < (omega : Euc3) (2 : Fin 3)) :
    ∀ᶠ y : KWSeamm280.X3 in nhds (polarMap 0 (1, omega)), 0 < direction 0 y (2 : Fin 3) := by
  have hb_dir : 0 < direction 0 (polarMap 0 (1, omega)) (2 : Fin 3) := by
    rw [direction_polarMap_unit omega]
    exact hb
  exact (continuousAt_direction_height_polarMap_unit omega).tendsto.eventually
    (lt_mem_nhds hb_dir)

theorem retraction_sub_eventuallyEq_zero
    (omega : Sphere3)
    (hb : 0 < (omega : Euc3) (2 : Fin 3))
    (f g : Euc3 → CValue)
    (heq : ∀ eta : Sphere3, 0 < (eta : Euc3) (2 : Fin 3) →
      f (eta : Euc3) = g (eta : Euc3)) :
    (fun y : KWSeamm280.X3 => (f (direction 0 y) - g (direction 0 y))) =ᶠ[nhds (polarMap 0 (1, omega))]
      (fun _ : KWSeamm280.X3 => (0 : CValue)) := by
  have hev_ne : ∀ᶠ y : KWSeamm280.X3 in nhds (polarMap 0 (1, omega)), y ≠ center 0 :=
    isOpen_compl_singleton.mem_nhds (polarMap_unit_ne_center omega)
  have hev_pos : ∀ᶠ y : KWSeamm280.X3 in nhds (polarMap 0 (1, omega)), 0 < direction 0 y (2 : Fin 3) :=
    eventually_direction_pos_height omega hb
  filter_upwards [hev_ne, hev_pos] with y hy hpos
  let eta : Sphere3 := ⟨direction 0 y, direction_mem_sphere hy⟩
  have hfg : f (direction 0 y) = g (direction 0 y) := heq eta hpos
  exact sub_eq_zero.mpr hfg

theorem fderiv_sub_comp_direction_eq_zero
    (omega : Sphere3)
    (hb : 0 < (omega : Euc3) (2 : Fin 3))
    (f g : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (hg : DifferentiableAt ℝ g (omega : Euc3))
    (heq : ∀ eta : Sphere3, 0 < (eta : Euc3) (2 : Fin 3) →
      f (eta : Euc3) = g (eta : Euc3)) :
    (fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3)).comp
      (Input2PolarTensorDerivative957.directionFDeriv 0 (polarMap 0 (1, omega))) = 0 := by
  let h : Euc3 → CValue := fun z => f z - g z
  have hh : DifferentiableAt ℝ h (omega : Euc3) := hf.sub hg
  have hh_dir : HasFDerivAt h (fderiv ℝ h (omega : Euc3))
      (direction 0 (polarMap 0 (1, omega))) := by
    rw [direction_polarMap_unit omega]
    exact hh.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : KWSeamm280.X3 => h (direction 0 y))
      ((fderiv ℝ h (omega : Euc3)).comp
        (Input2PolarTensorDerivative957.directionFDeriv 0 (polarMap 0 (1, omega))))
      (polarMap 0 (1, omega)) :=
    hh_dir.comp (polarMap 0 (1, omega)) (hasFDerivAt_direction_polarMap_unit omega)
  have hcomp_zero : HasFDerivAt (fun y : KWSeamm280.X3 => h (direction 0 y))
      (0 : KWSeamm280.X3 →L[ℝ] CValue) (polarMap 0 (1, omega)) :=
    (hasFDerivAt_const (0 : CValue) (polarMap 0 (1, omega))).congr_of_eventuallyEq
      (retraction_sub_eventuallyEq_zero omega hb f g heq)
  exact hcomp.fderiv.symm.trans hcomp_zero.fderiv

theorem fderiv_sub_tangential_direction_eq_zero
    (omega : Sphere3)
    (hb : 0 < (omega : Euc3) (2 : Fin 3))
    (f g : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (hg : DifferentiableAt ℝ g (omega : Euc3))
    (heq : ∀ eta : Sphere3, 0 < (eta : Euc3) (2 : Fin 3) →
      f (eta : Euc3) = g (eta : Euc3))
    (j : Fin 3) :
    fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3)
      (((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) -
        ((omega : Euc3) j) • (omega : Euc3)) = 0 := by
  have hcomp := fderiv_sub_comp_direction_eq_zero omega hb f g hf hg heq
  have hj := congrArg (fun L : KWSeamm280.X3 →L[ℝ] CValue => L (Pi.single j 1)) hcomp
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    directionFDeriv_polarMap_unit_apply_single omega j] using hj

theorem fderiv_sub_single_eq_normal_smul
    (omega : Sphere3)
    (hb : 0 < (omega : Euc3) (2 : Fin 3))
    (f g : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (hg : DifferentiableAt ℝ g (omega : Euc3))
    (heq : ∀ eta : Sphere3, 0 < (eta : Euc3) (2 : Fin 3) →
      f (eta : Euc3) = g (eta : Euc3))
    (j : Fin 3) :
    fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3)
      ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)) =
      ((omega : Euc3) j) •
        fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3) (omega : Euc3) := by
  have htan := fderiv_sub_tangential_direction_eq_zero omega hb f g hf hg heq j
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at htan
  exact sub_eq_zero.mp htan

theorem real_smul_eq_complex_smul (r : ℝ) (z : CValue) :
    r • z = (r : ℂ) • z := by
  ext a
  exact Complex.real_smul

theorem sum_tangentialC_fderiv_sub_eq_zero
    (omega : Sphere3)
    (hb : 0 < (omega : Euc3) (2 : Fin 3))
    (f g : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (hg : DifferentiableAt ℝ g (omega : Euc3))
    (heq : ∀ eta : Sphere3, 0 < (eta : Euc3) (2 : Fin 3) →
      f (eta : Euc3) = g (eta : Euc3)) :
    (∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
        (fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3)
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) = 0 := by
  have hsum :
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
          (fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
      (∑ j : Fin 3,
        ((omega : Euc3) j : ℂ) •
          Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
            (fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3) (omega : Euc3))) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_sub_single_eq_normal_smul omega hb f g hf hg heq j,
      real_smul_eq_complex_smul, Input2ActualAngularPrincipal268.tangentialC_smul]
  rw [hsum]
  exact Input2ActualAngularPrincipal268.tangential_sum_zero omega
    (fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3) (omega : Euc3))

theorem fderiv_sub_apply
    (omega : Sphere3)
    (f g : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (hg : DifferentiableAt ℝ g (omega : Euc3))
    (v : Euc3) :
    fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3) v =
      fderiv ℝ f (omega : Euc3) v - fderiv ℝ g (omega : Euc3) v := by
  have hsub : fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3) =
      fderiv ℝ f (omega : Euc3) - fderiv ℝ g (omega : Euc3) :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [hsub, ContinuousLinearMap.sub_apply]

theorem angular_principal_extension_independent
    (omega : Sphere3)
    (hb : 0 < (omega : Euc3) (2 : Fin 3))
    (f g : Euc3 → CValue)
    (hf : DifferentiableAt ℝ f (omega : Euc3))
    (hg : DifferentiableAt ℝ g (omega : Euc3))
    (heq : ∀ eta : Sphere3, 0 < (eta : Euc3) (2 : Fin 3) →
      f (eta : Euc3) = g (eta : Euc3)) :
    (∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
        (fderiv ℝ f (omega : Euc3)
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
    (∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
        (fderiv ℝ g (omega : Euc3)
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) := by
  have hzero := sum_tangentialC_fderiv_sub_eq_zero omega hb f g hf hg heq
  have hsplit :
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
          (fderiv ℝ (fun z : Euc3 => f z - g z) (omega : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
          (fderiv ℝ f (omega : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (omega : Euc3) j
          (fderiv ℝ g (omega : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_sub_apply omega f g hf hg,
      Input2ActualAngularPrincipal268.tangentialC_sub]
  rw [hsplit] at hzero
  exact sub_eq_zero.mp hzero

end Input2AngularExtensionIndependence272
