import PoleHbrJoinLiteral1453
import Input2PoleREquation457
import PoleEnergy1473

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology
open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra

namespace Input2PoleHbsumLiteral466

theorem pole_hbsum_literal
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
    (hL2 : IntegrableOn (fun b => ‖v b‖ ^ 2) (Set.Ioo (0 : ℝ) 1))
    (G : ℝ → CValue →L[ℝ] CValue)
    (hGform : ∀ (r : ℝ) (u : CValue), G r u =
      -((((Real.sqrt (1 - r ^ 2))⁻¹ : ℝ) : ℂ) •
        KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2
          (μ • u +
            KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 1
              (gc u - κ • u)) +
            Input2ActualRadialClifford268.radialGamma
              (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
              (Input2ChargeOnePotentialClifford269.complexPot
                (![r, 0, Real.sqrt (1 - r ^ 2)] : Fin 3 → ℝ)
                ((Real.sqrt (1 - r ^ 2))⁻¹ + Real.sqrt (1 - r ^ 2))
                ((Real.sqrt (1 - r ^ 2))⁻¹) r 0 u) +
            u))))
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hGc : ContinuousOn G (Set.Ioc (0 : ℝ) d))
    (hGK : ∃ K : ℝ, ∀ r ∈ Set.Ioc (0 : ℝ) d, ‖G r‖ ≤ K) :
    Tendsto (fun η : ℝ =>
      η⁻¹ * (∫ r in (η / 2)..η, r * ‖v (Real.sqrt (1 - r ^ 2))‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨E, h, hE, hh, P, hP⟩ :=
    PoleHbrJoinLiteral1453.literal_branch_limits D' hD' Ag hAg gc hgc k
  obtain ⟨K, hK⟩ := hGK
  have hv : ContinuousOn v (Set.Ioo (0 : ℝ) 1) :=
    fun b hb => (hvd b hb).continuousAt.continuousWithinAt
  have hM := Input2PoleEnergy459.pole_energy_bound v hv hL2 hd hd1
  have hu : ∀ r ∈ Set.Ioc (0 : ℝ) d,
      HasDerivAt (fun s : ℝ => v (Real.sqrt (1 - s ^ 2)))
        ((1 / r) • E ((-(k : ℝ)) • v (Real.sqrt (1 - r ^ 2)) +
          h (v (Real.sqrt (1 - r ^ 2)))) + G r (v (Real.sqrt (1 - r ^ 2)))) r := by
    intro r hr
    rw [hGform]
    exact Input2PoleREquation457.pole_r_equation gc κ k hκ A B hAeq hBform
      E h hE hh v v' μ hvd heq hd hd1 r hr
  exact (hP d K _ hd G hGc hK (fun r => v (Real.sqrt (1 - r ^ 2))) hu hM).2

end Input2PoleHbsumLiteral466
