import CPhysWeightedHardyPointwise120

set_option autoImplicit false
open scoped BigOperators
namespace CPhysWeightedHardyApplicationCtl534

/-- The consumer seam preserves the supplier's complete telescope. -/
theorem integrand (h : ℝ) (x y : KWCPhys363.C24) :
    KWCPhys363.p h * KWCPhys363.square (y - ((1 / (2 * h) : ℝ) : ℂ) • x) =
      KWCPhys363.p h * KWCPhys363.square y -
        KWCPhys363.p h / h * (∑ k : Fin 24, starRingEnd ℂ (x k) * y k).re +
        KWCPhys363.p h * KWCPhys363.square x / (4 * h ^ 2) :=
  CPhysWeightedHardyPointwise120.weighted_hardy_complete_square h x y

noncomputable def e0 : KWCPhys363.C24 := Pi.single 0 1

theorem interior_instance :
    KWCPhys363.p (1 / 2) *
        KWCPhys363.square (e0 - ((1 / (2 * (1 / 2)) : ℝ) : ℂ) • e0) =
      KWCPhys363.p (1 / 2) * KWCPhys363.square e0 -
        KWCPhys363.p (1 / 2) / (1 / 2) *
          (∑ k : Fin 24, starRingEnd ℂ (e0 k) * e0 k).re +
        KWCPhys363.p (1 / 2) * KWCPhys363.square e0 / (4 * (1 / 2) ^ 2) :=
  integrand (1 / 2) e0 e0

theorem zero_instance (x y : KWCPhys363.C24) :
    KWCPhys363.p 0 * KWCPhys363.square (y - ((1 / (2 * 0) : ℝ) : ℂ) • x) =
      KWCPhys363.p 0 * KWCPhys363.square y -
        KWCPhys363.p 0 / 0 * (∑ k : Fin 24, starRingEnd ℂ (x k) * y k).re +
        KWCPhys363.p 0 * KWCPhys363.square x / (4 * 0 ^ 2) :=
  integrand 0 x y

theorem floor (x y : KWCPhys363.C24) :
    KWCPhys363.p 0 * KWCPhys363.square (y - ((1 / (2 * 0) : ℝ) : ℂ) • x) =
      KWCPhys363.square y := by simp [KWCPhys363.p]

theorem positive_face (x y : KWCPhys363.C24) :
    KWCPhys363.p 1 * KWCPhys363.square (y - ((1 / (2 * 1) : ℝ) : ℂ) • x) = 0 := by
  simp [KWCPhys363.p]

theorem negative_face (x y : KWCPhys363.C24) :
    KWCPhys363.p (-1) * KWCPhys363.square (y - ((1 / (2 * (-1)) : ℝ) : ℂ) • x) = 0 := by
  norm_num [KWCPhys363.p]

end CPhysWeightedHardyApplicationCtl534
