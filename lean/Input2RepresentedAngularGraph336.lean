import Input2AngularCoreSubmodule336
import Input2AngularFullActionLinearity336
import Input2AngularActionDescent332
set_option autoImplicit false
set_option linter.unusedVariables false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace Input2RepresentedAngularGraph336

/-- Output stability on any submodule `C` characterized by `hC`: for every admissible `f`
and every genuine `MemLp 2` witness `ho` for its literal raw full angular action, the
output class `ho.toLp _` belongs to `C` (via the single smooth regulated representative `H`
from `Input2AngularFullRepresentative288.angular_full_action_representative` and
`Input2AngularCoreSubmodule336.smooth_restriction_memLp`). -/
theorem action_toLp_mem_core
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C ↔
        ∃ f : Euc3 → CValue,
          (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
            {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
          ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
            hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x)
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (ho : MemLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (f (n : Euc3))) - f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) :
    ho.toLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (f (n : Euc3))) - f (n : Euc3)) ∈ C := by
  obtain ⟨H, hH_smooth, hH_supp, hH_eq⟩ :=
    Input2AngularFullRepresentative288.angular_full_action_representative f hf hKf
  have hH_adm : ContDiff ℝ ∞ H ∧ tsupport (fun n : Sphere3 => H (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)} :=
    ⟨hH_smooth, hH_supp.trans hKf⟩
  have hH_mem : MemLp (fun n : Sphere3 => H (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) :=
    Input2AngularCoreSubmodule336.smooth_restriction_memLp H hH_smooth
  have hae : (fun n : Sphere3 => H (n : Euc3)) =ᵐ[
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})]
      (fun n : Sphere3 =>
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
            (fderiv ℝ f (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
            (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
            (f (n : Euc3))) - f (n : Euc3)) := by
    filter_upwards [ae_restrict_mem Input2AngularActionClass332.measurableSet_pos_height]
      with n hn
    exact hH_eq n hn
  exact (hC _).mpr ⟨H, hH_adm, hH_mem, MemLp.toLp_congr hH_mem ho hae⟩

/-- Witness- and representative-independence of the output `toLp` class: if two admissible
fields `f, g` have equal input `toLp` classes under any input `MemLp` witnesses `hif, hig`,
then their literal raw full actions have equal output `toLp` classes under any output
`MemLp` witnesses `hof, hog`. -/
theorem action_toLp_eq_of_input_toLp_eq
    (f g : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hg : ContDiff ℝ ∞ g)
    (hKg : tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hif : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hig : MemLp (fun n : Sphere3 => g (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hof : MemLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (f (n : Euc3))) - f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hog : MemLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ g (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (g (n : Euc3))) - g (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hin : hif.toLp (fun n : Sphere3 => f (n : Euc3)) =
      hig.toLp (fun n : Sphere3 => g (n : Euc3))) :
    hof.toLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (f (n : Euc3))) - f (n : Euc3)) =
    hog.toLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ g (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (g (n : Euc3))) - g (n : Euc3)) := by
  have heq : (fun n : Sphere3 => f (n : Euc3)) =ᵐ[
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})]
      (fun n : Sphere3 => g (n : Euc3)) :=
    (MemLp.toLp_eq_toLp_iff hif hig).mp hin
  have hae :=
    (Input2AngularActionDescent332.full_action_ae_descent f g hf hg hKf hKg heq).1
  exact MemLp.toLp_congr hof hog hae

/-- Output class additivity: for smooth `f, g` and any output `MemLp` witnesses, the `toLp`
class of the action of `f + g` equals the sum of the `toLp` classes of the actions of `f` and `g`. -/
theorem action_toLp_add
    (f g : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g)
    (hof : MemLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (f (n : Euc3))) - f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hog : MemLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ g (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (g (n : Euc3))) - g (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hofg : MemLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ (f + g) (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          ((f + g) (n : Euc3))) - (f + g) (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) :
    hofg.toLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ (f + g) (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          ((f + g) (n : Euc3))) - (f + g) (n : Euc3)) =
    hof.toLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (f (n : Euc3))) - f (n : Euc3)) +
    hog.toLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ g (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (g (n : Euc3))) - g (n : Euc3)) := by
  have hae : (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ (f + g) (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          ((f + g) (n : Euc3))) - (f + g) (n : Euc3)) =ᵐ[
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})]
      ((fun n : Sphere3 =>
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
            (fderiv ℝ f (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
            (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
            (f (n : Euc3))) - f (n : Euc3)) +
      (fun n : Sphere3 =>
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
            (fderiv ℝ g (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
            (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
            (g (n : Euc3))) - g (n : Euc3))) := by
    refine Filter.Eventually.of_forall fun n => ?_
    exact (Input2AngularFullActionLinearity336.full_action_add_smul f g (n : Euc3) 0
      (hf.differentiable (by simp) (n : Euc3))
      (hg.differentiable (by simp) (n : Euc3))).1
  exact (MemLp.toLp_congr hofg (hof.add hog) hae).trans (MemLp.toLp_add hof hog)

/-- Output class complex homogeneity: for smooth `f`, `c : ℂ`, and any output `MemLp`
witnesses, the `toLp` class of the action of `c • f` equals `c` times the `toLp` class
of the action of `f`. -/
theorem action_toLp_smul
    (f : Euc3 → CValue)
    (hf : ContDiff ℝ ∞ f)
    (c : ℂ)
    (hof : MemLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (f (n : Euc3))) - f (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hocf : MemLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ (c • f) (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          ((c • f) (n : Euc3))) - (c • f) (n : Euc3)) 2
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})) :
    hocf.toLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ (c • f) (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          ((c • f) (n : Euc3))) - (c • f) (n : Euc3)) =
    c • hof.toLp (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ f (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          (f (n : Euc3))) - f (n : Euc3)) := by
  have hae : (fun n : Sphere3 =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
          (fderiv ℝ (c • f) (n : Euc3)
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
          (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
          ((c • f) (n : Euc3))) - (c • f) (n : Euc3)) =ᵐ[
      ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})]
      (c • (fun n : Sphere3 =>
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
            (fderiv ℝ f (n : Euc3)
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
        Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
          (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
            (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹) ((n : Euc3) 0) ((n : Euc3) 1)
            (f (n : Euc3))) - f (n : Euc3))) := by
    refine Filter.Eventually.of_forall fun n => ?_
    exact (Input2AngularFullActionLinearity336.full_action_add_smul f f (n : Euc3) c
      (hf.differentiable (by simp) (n : Euc3))
      (hf.differentiable (by simp) (n : Euc3))).2
  exact (MemLp.toLp_congr hocf (hof.const_smul c) hae).trans (MemLp.toLp_const_smul c hof)

theorem represented_endomorphism_graph :
    let sigmaPlus : Measure Sphere3 := ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    let K := Lp CValue 2 sigmaPlus
    let admissible : (Euc3 → CValue) → Prop := fun f =>
      ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
    let action : (Euc3 → CValue) → Euc3 → CValue := fun h q =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ h q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (h q)) - h q
    ∀ (C : Submodule ℂ K)
      (hC : ∀ x : K, x ∈ C ↔
        ∃ f : Euc3 → CValue, admissible f ∧
          ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus,
            hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x),
      ∃! B : C →ₗ[ℂ] C,
        (∀ (f : Euc3 → CValue), admissible f →
          ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
            (ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus),
            ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
              (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ : K) =
                ho.toLp (fun n : Sphere3 => action f (n : Euc3))) ∧
        (∀ x y : K,
          (∃ hx : x ∈ C, (B ⟨x, hx⟩ : K) = y) ↔
            ∃ f : Euc3 → CValue, admissible f ∧
              ∃ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
                (ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus),
                hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x ∧
                  ho.toLp (fun n : Sphere3 => action f (n : Euc3)) = y) := by
  intro sigmaPlus K admissible action C hC
  have h_out : ∀ u : C, ∃ y : C,
      ∀ (f : Euc3 → CValue), admissible f →
        ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
          (ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = (u : K) →
            (y : K) = ho.toLp (fun n : Sphere3 => action f (n : Euc3)) := by
    intro u
    obtain ⟨f₀, ⟨hf₀, hKf₀⟩, hi₀, hiu₀⟩ := (hC (u : K)).mp u.2
    have ho₀ : MemLp (fun n : Sphere3 => action f₀ (n : Euc3)) 2 sigmaPlus :=
      (Input2AngularActionClass332.full_action_class f₀ hf₀ hKf₀).1
    have hy₀ : ho₀.toLp (fun n : Sphere3 => action f₀ (n : Euc3)) ∈ C :=
      action_toLp_mem_core C hC f₀ hf₀ hKf₀ ho₀
    refine ⟨⟨ho₀.toLp (fun n : Sphere3 => action f₀ (n : Euc3)), hy₀⟩, ?_⟩
    intro f ⟨hf, hKf⟩ hi ho hiu
    exact action_toLp_eq_of_input_toLp_eq f₀ f hf₀ hKf₀ hf hKf hi₀ hi ho₀ ho
      (hiu₀.trans hiu.symm)
  let B_fun : C → C := fun u => Classical.choose (h_out u)
  have hB_fun : ∀ (u : C) (f : Euc3 → CValue), admissible f →
      ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
        (ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus),
        hi.toLp (fun n : Sphere3 => f (n : Euc3)) = (u : K) →
          (B_fun u : K) = ho.toLp (fun n : Sphere3 => action f (n : Euc3)) :=
    fun u => Classical.choose_spec (h_out u)
  have hB_add : ∀ u v : C, B_fun (u + v) = B_fun u + B_fun v := by
    intro u v
    obtain ⟨f, ⟨hf, hKf⟩, hif, hifu⟩ := (hC (u : K)).mp u.2
    obtain ⟨g, ⟨hg, hKg⟩, hig, higv⟩ := (hC (v : K)).mp v.2
    have hof : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus :=
      (Input2AngularActionClass332.full_action_class f hf hKf).1
    have hog : MemLp (fun n : Sphere3 => action g (n : Euc3)) 2 sigmaPlus :=
      (Input2AngularActionClass332.full_action_class g hg hKg).1
    have hfg_adm : admissible (f + g) :=
      ⟨hf.add hg, tsupport_add.trans (Set.union_subset hKf hKg)⟩
    have hifg : MemLp (fun n : Sphere3 => (f + g) (n : Euc3)) 2 sigmaPlus :=
      hif.add hig
    have hofg : MemLp (fun n : Sphere3 => action (f + g) (n : Euc3)) 2 sigmaPlus :=
      (Input2AngularActionClass332.full_action_class (f + g) hfg_adm.1 hfg_adm.2).1
    have hifguv : hifg.toLp (fun n : Sphere3 => (f + g) (n : Euc3)) = ((u + v : C) : K) := by
      change (hif.add hig).toLp ((fun n : Sphere3 => f (n : Euc3)) +
        (fun n : Sphere3 => g (n : Euc3))) = (u : K) + (v : K)
      rw [MemLp.toLp_add, hifu, higv]
    apply Subtype.ext
    change (B_fun (u + v) : K) = (B_fun u : K) + (B_fun v : K)
    rw [hB_fun (u + v) (f + g) hfg_adm hifg hofg hifguv,
      hB_fun u f ⟨hf, hKf⟩ hif hof hifu,
      hB_fun v g ⟨hg, hKg⟩ hig hog higv]
    exact action_toLp_add f g hf hg hof hog hofg
  have hB_smul : ∀ (c : ℂ) (u : C), B_fun (c • u) = c • B_fun u := by
    intro c u
    obtain ⟨f, ⟨hf, hKf⟩, hif, hifu⟩ := (hC (u : K)).mp u.2
    have hof : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus :=
      (Input2AngularActionClass332.full_action_class f hf hKf).1
    have hcf_adm : admissible (c • f) :=
      ⟨hf.const_smul c, (tsupport_smul_subset_right (fun _ : Sphere3 => c)
        (fun n : Sphere3 => f (n : Euc3))).trans hKf⟩
    have hicf : MemLp (fun n : Sphere3 => (c • f) (n : Euc3)) 2 sigmaPlus :=
      hif.const_smul c
    have hocf : MemLp (fun n : Sphere3 => action (c • f) (n : Euc3)) 2 sigmaPlus :=
      (Input2AngularActionClass332.full_action_class (c • f) hcf_adm.1 hcf_adm.2).1
    have hicfcu : hicf.toLp (fun n : Sphere3 => (c • f) (n : Euc3)) = ((c • u : C) : K) := by
      change (hif.const_smul c).toLp (c • (fun n : Sphere3 => f (n : Euc3))) = c • (u : K)
      rw [MemLp.toLp_const_smul, hifu]
    apply Subtype.ext
    change (B_fun (c • u) : K) = c • (B_fun u : K)
    rw [hB_fun (c • u) (c • f) hcf_adm hicf hocf hicfcu,
      hB_fun u f ⟨hf, hKf⟩ hif hof hifu]
    exact action_toLp_smul f hf c hof hocf
  let B : C →ₗ[ℂ] C :=
    { toFun := B_fun
      map_add' := hB_add
      map_smul' := hB_smul }
  have hB_val : ∀ (f : Euc3 → CValue), admissible f →
      ∀ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
        (ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus),
        ∃ hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C,
          (B ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ : K) =
            ho.toLp (fun n : Sphere3 => action f (n : Euc3)) := by
    intro f hf hi ho
    have hx : hi.toLp (fun n : Sphere3 => f (n : Euc3)) ∈ C :=
      (hC (hi.toLp (fun n : Sphere3 => f (n : Euc3)))).mpr ⟨f, hf, hi, rfl⟩
    exact ⟨hx, hB_fun ⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx⟩ f hf hi ho rfl⟩
  have hB_graph : ∀ x y : K,
      (∃ hx : x ∈ C, (B ⟨x, hx⟩ : K) = y) ↔
        ∃ f : Euc3 → CValue, admissible f ∧
          ∃ (hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2 sigmaPlus)
            (ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus),
            hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x ∧
              ho.toLp (fun n : Sphere3 => action f (n : Euc3)) = y := by
    intro x y
    constructor
    · rintro ⟨hx, hBy⟩
      obtain ⟨f, ⟨hf, hKf⟩, hi, hix⟩ := (hC x).mp hx
      have ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus :=
        (Input2AngularActionClass332.full_action_class f hf hKf).1
      have hBf : (B ⟨x, hx⟩ : K) = ho.toLp (fun n : Sphere3 => action f (n : Euc3)) :=
        hB_fun ⟨x, hx⟩ f ⟨hf, hKf⟩ hi ho hix
      exact ⟨f, ⟨hf, hKf⟩, hi, ho, hix, hBf.symm.trans hBy⟩
    · rintro ⟨f, hf, hi, ho, rfl, rfl⟩
      exact hB_val f hf hi ho
  refine ⟨B, ⟨hB_val, hB_graph⟩, ?_⟩
  rintro B' ⟨hB'_val, _hB'_graph⟩
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  obtain ⟨f, ⟨hf, hKf⟩, hi, hiu⟩ := (hC (u : K)).mp u.2
  have ho : MemLp (fun n : Sphere3 => action f (n : Euc3)) 2 sigmaPlus :=
    (Input2AngularActionClass332.full_action_class f hf hKf).1
  obtain ⟨hx', hB'f⟩ := hB'_val f ⟨hf, hKf⟩ hi ho
  have hu_eq : (⟨hi.toLp (fun n : Sphere3 => f (n : Euc3)), hx'⟩ : C) = u :=
    Subtype.ext hiu
  have hB'u : (B' u : K) = ho.toLp (fun n : Sphere3 => action f (n : Euc3)) := by
    rw [← hu_eq]
    exact hB'f
  have hBu : (B u : K) = ho.toLp (fun n : Sphere3 => action f (n : Euc3)) :=
    hB_fun u f ⟨hf, hKf⟩ hi ho hiu
  exact hB'u.trans hBu.symm

end Input2RepresentedAngularGraph336
