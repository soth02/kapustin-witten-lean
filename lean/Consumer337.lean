import SameWitness337

set_option autoImplicit false
noncomputable section
namespace HRKSameWitness337
open MeasureTheory Set HRKFiniteRank314

/-- Witness-erasing child for constructive finite-net work, without asserting HRK. -/
theorem rkB_approximation (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (f : Lp F 2 (mu R)) (hf : f ∈ KWEnergyRestrict170.rkFamily R) :
    ∃ g : Lp F 2 (mu R), g ∈ cellSpan R N ∧ ‖g‖ ≤ 1 ∧
      ‖f - g‖ ≤ Real.sqrt 3 * (2 * (2 * R + 2) / (N : ℝ)) := by
  obtain ⟨w, _hw, _hc, _hs, _he, _hrep, herr, hnorm, hspan⟩ :=
    rkB_family R hR N hN f hf
  exact ⟨pnClass R N w, hspan, hnorm, herr⟩

/-- The exact bundle is inhabited on the literal family at R=0, N=1. -/
theorem rkB_zero_instance :
    ∃ w : SP → F,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧
      HasCompactSupport w ∧
      tsupport w ⊆ KWEnergyRestrict170.Uset 0 ∧
      KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset 0) w ≤ 1 ∧
      ((0 : Lp F 2 (mu 0)) : SP → F) =ᵐ[mu 0] w ∧
      ‖(0 : Lp F 2 (mu 0)) - pnClass 0 1 w‖ ≤
        Real.sqrt 3 * (2 * (2 * (0 : ℝ) + 2) / ((1 : ℕ) : ℝ)) ∧
      ‖pnClass 0 1 w‖ ≤ 1 ∧ pnClass 0 1 w ∈ cellSpan 0 1 :=
  rkB_family 0 le_rfl 1 le_rfl 0 (KWEnergyRestrict170.zero_mem_rkFamily 0)

end HRKSameWitness337
