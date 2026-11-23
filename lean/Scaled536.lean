import Banach476
import OneSided419
set_option autoImplicit false
noncomputable section
namespace KWLit
open Set Filter
open scoped Topology
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396

/-- The exact scaled directional-derivative expression appearing in 268 and 419. -/
noncomputable def scaledDeriv (r : ℝ → ℝ) (i : Fin 4) (f : StateField) : StateField :=
  fun p => r (p 3) • fderiv ℝ f p (Pi.single i 1)

/-- Order is independent of the torus chart-size index. Every word of length at most j
in the four scaled derivatives is C1 on the whole periodic interior. -/
noncomputable def ScaledC1InteriorAt : ℕ → (ℝ → ℝ) → StateField → Prop
  | 0, _, f => ContDiffOn ℝ 1 f Slab
  | j + 1, r, f => ContDiffOn ℝ 1 f Slab ∧
      ∀ i : Fin 4, ScaledC1InteriorAt j r (scaledDeriv r i f)

theorem scaledC1_base {j : ℕ} {r : ℝ → ℝ} {f : StateField}
    (h : ScaledC1InteriorAt j r f) : ContDiffOn ℝ 1 f Slab := by
  cases j with
  | zero => exact h
  | succ j => exact h.1

theorem scaledDeriv_congr {r : ℝ → ℝ} {f g : StateField}
    (h : EqOn f g Slab) (i : Fin 4) : EqOn (scaledDeriv r i f) (scaledDeriv r i g) Slab := by
  intro p hp
  have he : f =ᶠ[𝓝 p] g := Filter.eventually_of_mem (Slab_open.mem_nhds hp) h
  simp only [scaledDeriv, he.fderiv_eq]

theorem scaledC1_congr {j : ℕ} {r : ℝ → ℝ} {f g : StateField}
    (h : EqOn f g Slab) : ScaledC1InteriorAt j r f ↔ ScaledC1InteriorAt j r g := by
  induction j generalizing f g with
  | zero => exact ⟨fun hf => hf.congr h.symm, fun hg => hg.congr h⟩
  | succ j ih =>
    exact and_congr ⟨fun hf => hf.congr h.symm, fun hg => hg.congr h⟩
      (forall_congr' fun i => ih (scaledDeriv_congr h i))

theorem scaledC1_zero (j : ℕ) (r : ℝ → ℝ) : ScaledC1InteriorAt j r 0 := by
  induction j with
  | zero => exact contDiffOn_const
  | succ j ih =>
    refine ⟨contDiffOn_const, fun i => ?_⟩
    have hz : scaledDeriv r i 0 = 0 := by funext p; simp [scaledDeriv]
    rw [hz]; exact ih

theorem scaledC1_add {j : ℕ} {r : ℝ → ℝ} {f g : StateField}
    (hf : ScaledC1InteriorAt j r f) (hg : ScaledC1InteriorAt j r g) :
    ScaledC1InteriorAt j r (f + g) := by
  induction j generalizing f g with
  | zero => exact hf.add hg
  | succ j ih =>
    refine ⟨hf.1.add hg.1, fun i => ?_⟩
    have he : EqOn (scaledDeriv r i (f + g))
        (scaledDeriv r i f + scaledDeriv r i g) Slab := by
      intro p hp
      have df := (hf.1.differentiableOn le_rfl p hp).differentiableAt (Slab_open.mem_nhds hp)
      have dg := (hg.1.differentiableOn le_rfl p hp).differentiableAt (Slab_open.mem_nhds hp)
      simp only [scaledDeriv, Pi.add_def, fderiv_add df dg, ContinuousLinearMap.add_apply,
        smul_add, Pi.add_apply]
    exact (scaledC1_congr he).2 (ih (hf.2 i) (hg.2 i))

theorem scaledC1_smul {j : ℕ} {r : ℝ → ℝ} {f : StateField}
    (hf : ScaledC1InteriorAt j r f) (c : ℝ) : ScaledC1InteriorAt j r (c • f) := by
  induction j generalizing f with
  | zero => exact hf.const_smul c
  | succ j ih =>
    refine ⟨hf.1.const_smul c, fun i => ?_⟩
    have he : EqOn (scaledDeriv r i (c • f)) (c • scaledDeriv r i f) Slab := by
      intro p hp
      have df := (hf.1.differentiableOn le_rfl p hp).differentiableAt (Slab_open.mem_nhds hp)
      simp only [scaledDeriv, Pi.smul_def, fderiv_const_smul df, ContinuousLinearMap.smul_apply,
        Pi.smul_apply, smul_comm (r (p 3)) c]
    exact (scaledC1_congr he).2 (ih (hf.2 i))

noncomputable def normalizedLift (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u : MState k) : StateField :=
  fun p => r (p 3) ^ (-mu) • lift k u p

noncomputable def ScaledC1Interior (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u : MState k) : Prop :=
  ScaledC1InteriorAt 1 r (normalizedLift r k mu u)

theorem scaledC1Interior_order_one (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u : MState k) :
    ScaledC1Interior r k mu u = ScaledC1InteriorAt 1 r (normalizedLift r k mu u) := rfl

theorem normalizedLift_add (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u v : MState k) :
    normalizedLift r k mu (u + v) = normalizedLift r k mu u + normalizedLift r k mu v := by
  funext p
  simp only [normalizedLift, KWHmu396.lift_add, Pi.add_apply, smul_add]

theorem normalizedLift_smul (r : ℝ → ℝ) (k : ℕ) (mu c : ℝ) (u : MState k) :
    normalizedLift r k mu (c • u) = c • normalizedLift r k mu u := by
  funext p
  simp only [normalizedLift, KWHmu396.lift_smul, Pi.smul_apply, smul_comm _ c]

theorem normalizedLift_zero (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) :
    normalizedLift r k mu 0 = 0 := by
  funext p
  simp [normalizedLift, lift]

end KWLit
