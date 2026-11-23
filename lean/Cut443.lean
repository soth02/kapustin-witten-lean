import U2431
import Review419R
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric
open scoped Classical Topology
namespace KWCut443
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419
noncomputable def Qcut (k : ℕ) : Set Point := Q0box k ∩ {p | p 3 ≤ 3}
noncomputable def C0BoundCut {E : Type*} [NormedAddCommGroup E] (r : ℝ → ℝ) (k : ℕ) (gamma C : ℝ)
    (f : Point → E) : Prop :=
  (∀ p ∈ Qcut k, ‖f p‖ ≤ C) ∧
  (∀ p ∈ Qcut k, ∀ q ∈ Qcut k, dist p q ≤ r (p 3) / 2 →
    ‖f p - f q‖ ≤ C * (dist p q / r (p 3)) ^ gamma)
noncomputable def HmuGCut (r : ℝ → ℝ) (k : ℕ) (gamma mu : ℝ) : Set (MState k) := {v |
  let F : Point → KWA1BackgroundInteraction.State := fun p => r (p 3) ^ (-mu) • T268 k v p
  DifferentiableOn ℝ F (Q0box k) ∧ ∃ C : ℝ, 0 ≤ C ∧ C0BoundCut r k gamma C F ∧
    ∀ i : Fin 4, C0BoundCut r k gamma C (fun p => r (p 3) • fderiv ℝ F p (Pi.single i 1))}
noncomputable def HmuS1cut (k : ℕ) (mu : ℝ) : Set (MState k) :=
  {v | DifferentiableOn ℝ (lift k v) Slab ∧ v ∈ HmuGCut rS1 k (1/3) mu}
noncomputable def CutReg (k : ℕ) (lam : ℝ) : Prop :=
  ∀ mu : ℝ, lam < mu → mu < 1 → KsetS1 k (KWL0321.PhysLm0 k) lam ⊆ HmuS1cut k mu
theorem c0BoundCut_of_uncut {E : Type*} [NormedAddCommGroup E] {r : ℝ → ℝ} {k : ℕ}
    {gamma C : ℝ} {f : Point → E} (h : C0BoundW r k gamma C f) : C0BoundCut r k gamma C f :=
  ⟨fun p hp => h.1 p hp.1, fun p hp q hq hpq => h.2 p hp.1 q hq.1 hpq⟩
theorem hmuGCut_of_uncut {r : ℝ → ℝ} {k : ℕ} {gamma mu : ℝ} {v : MState k}
    (h : v ∈ HmuGW r k gamma mu) : v ∈ HmuGCut r k gamma mu := by
  obtain ⟨hd, C, hC, hf, hj⟩ := h
  exact ⟨hd, C, hC, c0BoundCut_of_uncut hf, fun i => c0BoundCut_of_uncut (hj i)⟩
theorem hmuS1cut_of_uncut {k : ℕ} {mu : ℝ} {v : MState k}
    (h : v ∈ HmuS1 k mu) : v ∈ HmuS1cut k mu := ⟨h.1, hmuGCut_of_uncut h.2⟩
theorem u2_mem_cut (k : ℕ) {mu : ℝ} (hmu : mu ≤ 1) :
    KWConjB414.u2 k ∈ HmuS1cut k mu :=
  hmuS1cut_of_uncut (KWOneSidedU2431.u2_HmuS1 k hmu)
end KWCut443
