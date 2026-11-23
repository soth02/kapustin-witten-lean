import Input2AngularFullRepresentative288
import Mathlib.Analysis.Calculus.FDeriv.Add
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators
namespace Input2AngularFullActionLinearity336

theorem reSlots_add (z w : CValue) :
    KWPairPrincipal314.reSlots (z + w) =
      KWPairPrincipal314.reSlots z + KWPairPrincipal314.reSlots w := by
  funext r k
  simp [KWPairPrincipal314.reSlots]

theorem imSlots_add (z w : CValue) :
    KWPairPrincipal314.imSlots (z + w) =
      KWPairPrincipal314.imSlots z + KWPairPrincipal314.imSlots w := by
  funext r k
  simp [KWPairPrincipal314.imSlots]

theorem reSlots_smul (c : ℂ) (z : CValue) :
    KWPairPrincipal314.reSlots (c • z) =
      c.re • KWPairPrincipal314.reSlots z + (-c.im) • KWPairPrincipal314.imSlots z := by
  funext r k
  simp [KWPairPrincipal314.reSlots, KWPairPrincipal314.imSlots, Complex.mul_re]
  ring

theorem imSlots_smul (c : ℂ) (z : CValue) :
    KWPairPrincipal314.imSlots (c • z) =
      c.re • KWPairPrincipal314.imSlots z + c.im • KWPairPrincipal314.reSlots z := by
  funext r k
  simp [KWPairPrincipal314.reSlots, KWPairPrincipal314.imSlots, Complex.mul_im]

theorem reconstructedPotential_add (a b g2 h p q : ℝ)
    (u v : Fin 8 → KWStaticKWAlgebra.Vec) :
    KWA3TransverseSymmetry.reconstructedPotential ![a, b, g2] h p q (u + v) =
      KWA3TransverseSymmetry.reconstructedPotential ![a, b, g2] h p q u +
        KWA3TransverseSymmetry.reconstructedPotential ![a, b, g2] h p q v := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [Input2ChargeOnePotentialClifford269.pot_closed_row0,
      Input2ChargeOnePotentialClifford269.pot_closed_row1,
      Input2ChargeOnePotentialClifford269.pot_closed_row2,
      Input2ChargeOnePotentialClifford269.pot_closed_row3,
      Input2ChargeOnePotentialClifford269.pot_closed_row4,
      Input2ChargeOnePotentialClifford269.pot_closed_row5,
      Input2ChargeOnePotentialClifford269.pot_closed_row6,
      Input2ChargeOnePotentialClifford269.pot_closed_row7] <;>
    ring

theorem reconstructedPotential_smul (a b g2 h p q t : ℝ)
    (u : Fin 8 → KWStaticKWAlgebra.Vec) :
    KWA3TransverseSymmetry.reconstructedPotential ![a, b, g2] h p q (t • u) =
      t • KWA3TransverseSymmetry.reconstructedPotential ![a, b, g2] h p q u := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [Input2ChargeOnePotentialClifford269.pot_closed_row0,
      Input2ChargeOnePotentialClifford269.pot_closed_row1,
      Input2ChargeOnePotentialClifford269.pot_closed_row2,
      Input2ChargeOnePotentialClifford269.pot_closed_row3,
      Input2ChargeOnePotentialClifford269.pot_closed_row4,
      Input2ChargeOnePotentialClifford269.pot_closed_row5,
      Input2ChargeOnePotentialClifford269.pot_closed_row6,
      Input2ChargeOnePotentialClifford269.pot_closed_row7] <;>
    ring

theorem complexify_smul (c : ℂ) (u v : Fin 8 → KWStaticKWAlgebra.Vec) :
    KWPairPrincipal314.complexify (c.re • u + (-c.im) • v) (c.re • v + c.im • u) =
      c • KWPairPrincipal314.complexify u v := by
  apply PiLp.ext
  intro rk
  apply Complex.ext
  · simp [KWPairPrincipal314.complexify, Complex.mul_re, Complex.mul_im]
    ring
  · simp [KWPairPrincipal314.complexify, Complex.mul_re, Complex.mul_im]

theorem complexPot_add (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z w : CValue) :
    Input2ChargeOnePotentialClifford269.complexPot n g2 h p q (z + w) =
      Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z +
        Input2ChargeOnePotentialClifford269.complexPot n g2 h p q w := by
  unfold Input2ChargeOnePotentialClifford269.complexPot
  rw [reSlots_add, imSlots_add, reconstructedPotential_add, reconstructedPotential_add,
    ← Input2ChargeOnePotentialClifford269.model_complexify_add]

theorem complexPot_smul (n : Fin 3 → ℝ) (g2 h p q : ℝ) (c : ℂ) (z : CValue) :
    Input2ChargeOnePotentialClifford269.complexPot n g2 h p q (c • z) =
      c • Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z := by
  unfold Input2ChargeOnePotentialClifford269.complexPot
  rw [reSlots_smul, imSlots_smul, reconstructedPotential_add, reconstructedPotential_add,
    reconstructedPotential_smul, reconstructedPotential_smul,
    reconstructedPotential_smul, reconstructedPotential_smul, complexify_smul]

theorem full_action_add_smul (f g : Euc3 → CValue) (q : Euc3) (c : ℂ)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    let action : (Euc3 → CValue) → Euc3 → CValue := fun h q =>
      (∑ j : Fin 3,
        Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
          (fderiv ℝ h q
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) -
      Input2ActualRadialClifford268.radialGamma (fun j => q j)
        (Input2ChargeOnePotentialClifford269.complexPot (fun j => q j)
          ((q 2)⁻¹ + q 2) ((q 2)⁻¹) (q 0) (q 1) (h q)) - h q
    action (fun x => f x + g x) q = action f q + action g q ∧
      action (fun x => c • f x) q = c • action f q := by
  intro action
  constructor
  · dsimp only [action]
    have hsum :
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
            (fderiv ℝ (fun x => f x + g x) q
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
            (fderiv ℝ f q
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) +
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
            (fderiv ℝ g q
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [fderiv_add hf hg, ContinuousLinearMap.add_apply,
        Input2ActualAngularPrincipal268.tangentialC_add]
    rw [hsum, complexPot_add, Input2ActualAngularPrincipal268.radialGamma_add]
    abel
  · dsimp only [action]
    have hsum :
        (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
            (fderiv ℝ (fun x => c • f x) q
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) =
        c • (∑ j : Fin 3,
          Input2ActualAngularPrincipal268.tangentialC (fun i => q i) j
            (fderiv ℝ f q
              ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [fderiv_const_smul hf c, ContinuousLinearMap.smul_apply,
        Input2ActualAngularPrincipal268.tangentialC_smul]
    rw [hsum, complexPot_smul, Input2ActualAngularPrincipal268.radialGamma_smul,
      ← smul_sub, ← smul_sub]

end Input2AngularFullActionLinearity336
