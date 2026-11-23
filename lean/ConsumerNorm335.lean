import RKBNorm335

set_option autoImplicit false
noncomputable section
namespace HRKNorm335
open MeasureTheory Set HRKFiniteRank314

/-- Exact application with the frozen witness telescope, retaining every binder. -/
theorem norm_consumer (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ KWEnergyRestrict170.Uset R)
    (he : KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1)
    (f : Lp F 2 (mu R)) (hrep : (f : SP → F) =ᵐ[mu R] w) :
    ‖pnClass R N w‖ ≤ 1 :=
  rkB_norm R hR N hN w hw hc hs he f hrep

/-- Only the norm leaf on the literal family; no approximation-error conclusion. -/
theorem rkB_family_norm (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (f : Lp F 2 (mu R)) (hf : f ∈ KWEnergyRestrict170.rkFamily R) :
    ∃ w : SP → F,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w ∧
      HasCompactSupport w ∧
      tsupport w ⊆ KWEnergyRestrict170.Uset R ∧
      KWEnergyRestrict170.h1EnergyOn (KWEnergyRestrict170.Uset R) w ≤ 1 ∧
      (f : SP → F) =ᵐ[mu R] w ∧
      ‖pnClass R N w‖ ≤ 1 := by
  obtain ⟨w, hw, hc, hs, he, hrep⟩ := hf
  exact ⟨w, hw, hc, hs, he, hrep, norm_consumer R hR N hN w hw hc hs he f hrep⟩

end HRKNorm335
