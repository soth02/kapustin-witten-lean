import CPhysDomainAnDensityContinuity115
import CPhysDomainPoleJetBound122
import CPhysDomainAngularPoleBound123
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory
namespace CPhysDomainAnDensityIntegrable138

/-- `square` is a sum of squared norms. -/
theorem square_nonneg (v : KWCPhys363.C24) : 0 ≤ KWCPhys363.square v := by
  unfold KWCPhys363.square
  exact Finset.sum_nonneg (fun k _ => sq_nonneg _)

/-- The literal four-term density is nonnegative on the open interval. -/
theorem anDensity_nonneg (n : ℤ) (g : KWCPhys363.P) (h : ℝ)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ KWCPhys363.AnDensity n g h := by
  have hp : 0 < KWCPhys363.p h := by
    unfold KWCPhys363.p; nlinarith [hh.1, hh.2]
  unfold KWCPhys363.AnDensity
  have h1 := square_nonneg (KWCPhys363.extend g h)
  have h2 := square_nonneg (KWCPhys363.heightDeriv g h)
  have h3 := square_nonneg (KWCPhys363.angular n g h)
  have h4 : 0 ≤ KWCPhys363.square (KWCPhys363.extend g h) / h ^ 2 :=
    div_nonneg h1 (sq_nonneg h)
  have h5 : 0 ≤ KWCPhys363.square (KWCPhys363.angular n g h) / KWCPhys363.p h :=
    div_nonneg h3 hp.le
  have h6 : 0 ≤ KWCPhys363.p h * KWCPhys363.square (KWCPhys363.heightDeriv g h) :=
    mul_nonneg hp.le h2
  linarith

/-- Pointwise bound of the literal density on `Ioo 0 1`, with a constant depending on
`n`, `g`, `hg` (PJV jet constant, PWB angular constant, Dn collar width). -/
theorem anDensity_bound (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ∃ K : ℝ, ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
      ‖KWCPhys363.AnDensity n g h‖ ≤ K := by
  obtain ⟨CJ, hCJ, hJ⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g hg
  obtain ⟨CA, hCA, hA⟩ := CPhysDomainAngularPoleBound123.domain_angular_pole_bound n g hg
  obtain ⟨ε, hε, hcol⟩ := hg.2
  refine ⟨CJ / 4 + CJ + CA + CJ / ε ^ 2, ?_⟩
  intro h hh
  have hp : 0 < KWCPhys363.p h := by
    unfold KWCPhys363.p; nlinarith [hh.1, hh.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (anDensity_nonneg n g h hh)]
  obtain ⟨hE, hD⟩ := hJ h hh
  have hAng : KWCPhys363.square (KWCPhys363.angular n g h) / KWCPhys363.p h ≤ CA := by
    rw [div_le_iff₀ hp]
    exact hA h ⟨hh.1, hh.2.le⟩
  have hHardy : KWCPhys363.square (KWCPhys363.extend g h) / h ^ 2 ≤ CJ / ε ^ 2 := by
    by_cases hl : h < ε
    · rw [CPhysDomainPoleJetBound122.collar_extend_zero g ε hcol h hl]
      have h0 : KWCPhys363.square (0 : KWCPhys363.C24) = 0 := by
        unfold KWCPhys363.square; simp
      rw [h0, zero_div]
      exact div_nonneg hCJ (sq_nonneg ε)
    · have hεh : ε ≤ h := le_of_not_lt hl
      have hε2 : 0 < ε ^ 2 := by positivity
      have hh2 : ε ^ 2 ≤ h ^ 2 := by nlinarith
      calc KWCPhys363.square (KWCPhys363.extend g h) / h ^ 2
          ≤ CJ / h ^ 2 := div_le_div_of_nonneg_right hE (sq_nonneg h)
        _ ≤ CJ / ε ^ 2 := div_le_div_of_nonneg_left hCJ hε2 hh2
  unfold KWCPhys363.AnDensity
  linarith

theorem domain_anDensity_integrable
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    IntegrableOn (fun h : ℝ => KWCPhys363.AnDensity n g h)
      (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := anDensity_bound n g hg
  refine ⟨(CPhysDomainAnDensityContinuity115.domain_anDensity_continuousOn_interior
      n g hg).aestronglyMeasurable measurableSet_Ioo, ?_⟩
  exact hasFiniteIntegral_restrict_of_bounded (C := K) measure_Ioo_lt_top
    (ae_restrict_of_forall_mem measurableSet_Ioo hK)

theorem domain_An_eq_ofReal_integral
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    KWCPhys363.An n g =
      ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1,
        KWCPhys363.AnDensity n g h) := by
  unfold KWCPhys363.An
  rw [ofReal_integral_eq_lintegral_ofReal (domain_anDensity_integrable n g hg)
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun h hh => anDensity_nonneg n g h hh))]
end CPhysDomainAnDensityIntegrable138
set_option pp.fullNames true
#print CPhysDomainAnDensityIntegrable138.domain_anDensity_integrable
#print CPhysDomainAnDensityIntegrable138.domain_An_eq_ofReal_integral
