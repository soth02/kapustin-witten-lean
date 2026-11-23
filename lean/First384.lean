import Main366
/-! Job 384 first test: the `rS^mu` factor lemma for the weighted field `wW k mu = r^mu * wT k`,
composed with accepted `KWG2366.BL_prod_trig` (via `Phi_BL`), at the explicit weight `mu = 1`. -/
noncomputable section
open Set Filter Metric
open scoped Topology Classical

namespace KWG2384
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWMW272R KWHoelder283S KWG1305S KWG2318 KWG2328 KWG2366

/-- Weighted tangentially varying field `r(y)^mu * sin(pi x0 / a k) * hy(y)` (the card's `r^mu * wT k`). -/
noncomputable def wW (k : ℕ) (mu : ℝ) : MState k := fun m => rS (m.2 : ℝ) ^ mu • wT k m

/-- The `rS^mu` factor lemma: on the chart cube the weight cancels, for every real `mu`. -/
theorem T_wW (k : ℕ) (mu : ℝ) {p : Point} (hp : p ∈ Q0box k) :
    (rS (p 3)) ^ (-mu) • T268 k (wW k mu) p = g k (p 0) • hy (p 3) := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]
  show rS (p 3) ^ (-mu) • (rS (p 3) ^ mu • wT k (proj k p (Q0box_y hp))) = g k (p 0) • hy (p 3)
  have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
  rw [smul_smul, Real.rpow_neg hr.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr mu).ne', one_smul]
  rfl

/-- First test (mu = 1): the weighted F-profile agrees with the `BL` profile `Phi k` on the chart cube. -/
theorem first_mu1 (k : ℕ) : BL (Phi k) ∧ ∀ p ∈ Q0box k,
    (rS (p 3)) ^ (-(1:ℝ)) • T268 k (wW k 1) p = Phi k p :=
  ⟨Phi_BL k, fun p hp => (T_wW k 1 hp).trans (by simp only [Phi, ← g_trig])⟩

end KWG2384
