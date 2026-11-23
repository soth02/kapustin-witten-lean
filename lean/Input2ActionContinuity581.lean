import Input2PotContinuity581
import Input2TangContinuity581
import Input2AngularFullActionLinearity336

set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
open scoped ContDiff BigOperators

namespace Input2ActionContinuity581

theorem pot_zero (n : Fin 3 → ℝ) (g2 h p q : ℝ) :
    Input2ChargeOnePotentialClifford269.complexPot n g2 h p q 0 = 0 := by
  simpa only [zero_smul] using
    Input2AngularFullActionLinearity336.complexPot_smul n g2 h p q (0 : ℂ) (0 : CValue)

set_option maxHeartbeats 800000 in
theorem zero_order_continuous (f : Euc3 → CValue) (hf : Continuous f)
    (hsupp : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :
    Continuous (fun n : Sphere3 =>
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹)
          ((n : Euc3) 0) ((n : Euc3) 1) (f (n : Euc3)))) := by
  apply continuous_iff_continuousAt.mpr
  intro n
  by_cases hn : n ∈ tsupport (fun n : Sphere3 => f (n : Euc3))
  · have hne : (n : Euc3) (2 : Fin 3) ≠ 0 := ne_of_gt (hsupp hn)
    have hopen : IsOpen {x : Euc3 × CValue | x.1 (2 : Fin 3) ≠ 0} :=
      isOpen_ne_fun ((EuclideanSpace.proj 2).continuous.comp continuous_fst) continuous_const
    have hp : ContinuousAt (fun x : Euc3 × CValue =>
        Input2ChargeOnePotentialClifford269.complexPot (fun j => x.1 j)
          ((x.1 2)⁻¹ + x.1 2) ((x.1 2)⁻¹) (x.1 0) (x.1 1) x.2)
        ((n : Euc3), f (n : Euc3)) :=
      Input2PotContinuity581.complexPot_continuousOn.continuousAt
      (hopen.mem_nhds (show ((n : Euc3), f (n : Euc3)) ∈
        {x : Euc3 × CValue | x.1 (2 : Fin 3) ≠ 0} from hne))
    have hpair : Continuous (fun m : Sphere3 => ((m : Euc3), f (m : Euc3))) :=
      continuous_subtype_val.prod_mk (hf.comp continuous_subtype_val)
    have hpull : ContinuousAt (fun m : Sphere3 =>
        Input2ChargeOnePotentialClifford269.complexPot (fun j => (m : Euc3) j)
          (((m : Euc3) 2)⁻¹ + (m : Euc3) 2) (((m : Euc3) 2)⁻¹)
          ((m : Euc3) 0) ((m : Euc3) 1) (f (m : Euc3))) n :=
      by have h := ContinuousAt.comp_of_eq hp hpair.continuousAt rfl; exact h
    exact Input2TangContinuity581.radialGamma_continuous.continuousAt.comp
      (continuous_subtype_val.continuousAt.prod hpull)
  · have hz := not_mem_tsupport_iff_eventuallyEq.mp hn
    apply Filter.EventuallyEq.continuousAt (y := (0 : CValue))
    filter_upwards [hz] with m hm
    simp only [Pi.zero_apply] at hm
    rw [hm, pot_zero, Input2ActualAngularPrincipal268.radialGamma_zero]

theorem derivative_continuous (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (v : Euc3) :
    Continuous (fun n : Sphere3 => fderiv ℝ f (n : Euc3) v) := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  exact (hd.comp continuous_subtype_val).clm_apply continuous_const

set_option maxHeartbeats 800000 in
theorem action_continuous (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :
    Continuous (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0)
          ((n : Euc3) 1) (f (n : Euc3))) - f (n : Euc3)) := by
  have ht : Continuous (fun n : Sphere3 => ∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
        (fderiv ℝ f (n : Euc3)
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) := by
    apply continuous_finset_sum
    intro j _
    exact (Input2TangContinuity581.tangentialC_continuous j).comp
      (continuous_subtype_val.prod_mk
        (derivative_continuous f hf _))
  exact (ht.sub (zero_order_continuous f hf.continuous hsupp)).sub
    (hf.continuous.comp continuous_subtype_val)

end Input2ActionContinuity581
