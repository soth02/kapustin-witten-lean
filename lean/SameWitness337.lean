import RKBError335
import ConsumerNorm335

set_option autoImplicit false
noncomputable section
namespace HRKFiniteRank314
open MeasureTheory Set

/-- The literal RK-B bundle, with one extraction of the original family witness. -/
theorem rkB_family (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (f : Lp F 2 (mu R)) (hf : f ∈ KWEnergyRestrict170.rkFamily R) :
    ∃ w : SP → F,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧
      HasCompactSupport w ∧
      tsupport w ⊆ KWEnergyRestrict170.Uset R ∧
      KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1 ∧
      (f : SP → F) =ᵐ[mu R] w ∧
      ‖f - pnClass R N w‖ ≤ Real.sqrt 3 * (2 * (2 * R + 2) / (N : ℝ)) ∧
      ‖pnClass R N w‖ ≤ 1 ∧
      pnClass R N w ∈ cellSpan R N := by
  obtain ⟨w, hw, hc, hs, he, hrep⟩ := hf
  exact ⟨w, hw, hc, hs, he, hrep,
    HRKError335.rkB_error R hR N hN w hw hc hs he f hrep,
    HRKNorm335.norm_consumer R hR N hN w hw hc hs he f hrep,
    pnClass_mem_cellSpan R N w⟩

end HRKFiniteRank314
