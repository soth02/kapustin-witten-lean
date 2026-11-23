import PoleHbsumLiteral1477
import Input2PoleRemainderExists460
import Input2PoleRemainder459
import Input2ComplexPotDecomp458

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra

namespace Input2LiteralHbsumClosed471

theorem literal_hbsum_closed
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z)))
    (κ : ℂ) (k : ℤ)
    (hκ : κ = ((k : ℝ) : ℂ) * Complex.I)
    (A B : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hBform : ∀ (b : ℝ) (φ : CValue), B b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ)
    (v v' : ℝ → CValue) (μ : ℂ)
    (hvd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' b) b)
    (heq : ∀ b ∈ Set.Ioo (0 : ℝ) 1, A b (v' b) + B b (v b) = μ • v b)
    (hL2 : IntegrableOn (fun b => ‖v b‖ ^ 2) (Set.Ioo (0 : ℝ) 1)) :
    Tendsto (fun η : ℝ =>
      η⁻¹ * (∫ r in (η / 2)..η, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hlin := Input2PoleResidueJoin408.gc_lin D' hD' Ag hAg gc hgc
  have hz : gc 0 = 0 := by
    have h := hlin 1 0 0
    simp only [one_smul, add_zero] at h
    exact add_eq_left.mp h.symm
  have hgadd (z w : CValue) : gc (z + w) = gc z + gc w := by
    simpa only [one_smul] using hlin 1 z w
  have hgsmul (c : ℂ) (z : CValue) : gc (c • z) = c • gc z := by
    simpa only [add_zero, hz] using hlin c z 0
  obtain ⟨G, hG⟩ := Input2PoleRemainderExists460.pole_remainder_exists gc hgadd hgsmul κ μ
  obtain ⟨hGc, hGK⟩ := Input2PoleRemainder459.pole_remainder_bounded gc κ μ
    (fun n g2 h p q z => Input2ComplexPotDecomp458.complexPot_param_decomposition n g2 h p q z)
    G hG (d := 1 / 2) (by norm_num) (by norm_num)
  exact Input2PoleHbsumLiteral466.pole_hbsum_literal D' hD' Ag hAg gc hgc κ k hκ
    A B hAeq hBform v v' μ hvd heq hL2 G hG (d := 1 / 2) (by norm_num) (by norm_num) hGc hGK


end Input2LiteralHbsumClosed471
