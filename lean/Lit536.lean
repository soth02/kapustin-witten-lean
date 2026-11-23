import Scaled536
set_option autoImplicit false
noncomputable section
namespace KWLit
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396
/-- First-order chart clause, connected below to the periodic predicate and accepted hF/hD. -/
noncomputable def FirstOrderChartC1 (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u : MState k) : Prop :=
  let F : StateField := fun p => r (p 3) ^ (-mu) • T268 k u p
  ContDiffOn ℝ 1 F (Q0box k) ∧
    ∀ i : Fin 4, ContDiffOn ℝ 1 (fun p => r (p 3) • fderiv ℝ F p (Pi.single i 1)) (Q0box k)
theorem chart_index_successor (k : ℕ) : a (k + 1) = a k + 1 := by
  simp only [a, Nat.cast_add, Nat.cast_one]
  ring
theorem hmuGS_exact (k : ℕ) (gamma mu : ℝ) :
    HmuGS k gamma mu = {u : MState k |
      DifferentiableOn ℝ (lift k u) Slab ∧
      let F : StateField := fun p => rS (p 3) ^ (-mu) • T268 k u p
      DifferentiableOn ℝ F (Q0box k) ∧ ∃ C : ℝ, 0 ≤ C ∧ C0Bound k gamma C F ∧
        ∀ i : Fin 4, C0Bound k gamma C
          (fun p => rS (p 3) • fderiv ℝ F p (Pi.single i 1))} := rfl

noncomputable def HmuSLit (k : ℕ) (mu : ℝ) : Set (MState k) :=
  HmuS k mu ∩ {u | ScaledC1Interior rS k mu u}

noncomputable def HmuS1Lit (k : ℕ) (mu : ℝ) : Set (MState k) :=
  KWOneSided419.HmuS1 k mu ∩ {u | ScaledC1Interior KWOneSided419.rS1 k mu u}

noncomputable def XlamS1Lit (k : ℕ) (lam : ℝ) : Set (MState k) :=
  KWOneSided419.XlamS1 k lam ∩ {u | ScaledC1Interior KWOneSided419.rS1 k lam u}

noncomputable def KsetS1Lit (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : Set (MState k) :=
  KWOneSided419.KsetS1 k Lm lam ∩ {u | ScaledC1Interior KWOneSided419.rS1 k lam u}

theorem hmuSLit_subset (k : ℕ) (mu : ℝ) : HmuSLit k mu ⊆ HmuS k mu := fun _ h => h.1
theorem hmuS1Lit_subset (k : ℕ) (mu : ℝ) :
    HmuS1Lit k mu ⊆ KWOneSided419.HmuS1 k mu := fun _ h => h.1
theorem xlamS1Lit_subset (k : ℕ) (lam : ℝ) :
    XlamS1Lit k lam ⊆ KWOneSided419.XlamS1 k lam := fun _ h => h.1
theorem ksetS1Lit_subset (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) :
    KsetS1Lit k Lm lam ⊆ KWOneSided419.KsetS1 k Lm lam := fun _ h => h.1

noncomputable def HmuSubLit (k : ℕ) (mu : ℝ) : Submodule ℝ (MState k) where
  carrier := HmuSLit k mu
  zero_mem' := by
    refine ⟨(HmuSub k mu).zero_mem, ?_⟩
    simp only [Set.mem_setOf_eq, ScaledC1Interior]
    rw [normalizedLift_zero]
    exact scaledC1_zero 1 rS
  add_mem' := by
    intro u v hu hv
    refine ⟨(HmuSub k mu).add_mem hu.1 hv.1, ?_⟩
    simp only [Set.mem_setOf_eq, ScaledC1Interior]
    rw [normalizedLift_add]
    exact scaledC1_add hu.2 hv.2
  smul_mem' := by
    intro c u hu
    refine ⟨(HmuSub k mu).smul_mem c hu.1, ?_⟩
    simp only [Set.mem_setOf_eq, ScaledC1Interior]
    rw [normalizedLift_smul]
    exact scaledC1_smul hu.2 c

theorem hmuSubLit_le (k : ℕ) (mu : ℝ) : HmuSubLit k mu ≤ HmuSub k mu := fun _ h => h.1
theorem hmuSubLit_carrier (k : ℕ) (mu : ℝ) :
    (HmuSubLit k mu : Set (MState k)) = HmuSLit k mu := rfl

theorem normalizedLift_chart (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u : MState k)
    {p : Point} (hp : p ∈ Q0box k) :
    normalizedLift r k mu u p = r (p 3) ^ (-mu) • T268 k u p := by
  simp only [normalizedLift, lift, T268, TV, LinearMap.coe_mk, AddHom.coe_mk,
    dif_pos hp, dif_pos (Q0box_y hp)]

theorem scaledDeriv_chart (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u : MState k)
    (i : Fin 4) {p : Point} (hp : p ∈ Q0box k) :
    scaledDeriv r i (normalizedLift r k mu u) p =
      r (p 3) • fderiv ℝ (fun q => r (q 3) ^ (-mu) • T268 k u q) p (Pi.single i 1) := by
  have he : normalizedLift r k mu u =ᶠ[nhds p]
      (fun q => r (q 3) ^ (-mu) • T268 k u q) :=
    Filter.eventually_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp)
      (fun q hq => normalizedLift_chart r k mu u hq)
  simp only [scaledDeriv, he.fderiv_eq]

theorem literal_chart_clause (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) (u : MState k)
    (h : ScaledC1Interior r k mu u) : FirstOrderChartC1 r k mu u := by
  have hs : Q0box k ⊆ Slab := fun _ hp => hp.2
  refine ⟨(h.1.mono hs).congr (fun p hp => (normalizedLift_chart r k mu u hp).symm), ?_⟩
  intro i
  exact ((h.2 i).mono hs).congr (fun p hp => (scaledDeriv_chart r k mu u i hp).symm)

theorem firstOrder_rS_hF (k : ℕ) (mu : ℝ) (u : MState k) :
    FirstOrderChartC1 rS k mu u ↔
      ContDiffOn ℝ 1 (KWFmu370.hF k mu u) (Q0box k) ∧
        ∀ i : Fin 4, ContDiffOn ℝ 1 (KWFmu370.hD k mu u i) (Q0box k) := Iff.rfl

theorem hmuSW_exact (r : ℝ → ℝ) (k : ℕ) (mu : ℝ) :
    KWOneSided419.HmuSW r k mu = {u : MState k |
      DifferentiableOn ℝ (lift k u) Slab ∧
      let F : StateField := fun p => r (p 3) ^ (-mu) • T268 k u p
      DifferentiableOn ℝ F (Q0box k) ∧ ∃ C : ℝ, 0 ≤ C ∧ KWOneSided419.C0BoundW r k (1/3) C F ∧
        ∀ i : Fin 4, KWOneSided419.C0BoundW r k (1/3) C (scaledDeriv r i F)} := rfl

theorem ksetS1Lit_mem_iff (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) (u : MState k) :
    u ∈ KsetS1Lit k Lm lam ↔ u ∈ XlamS1Lit k lam ∧ Lm u = 0 := by
  change ((u ∈ KWOneSided419.XlamS1 k lam ∧ Lm u = 0) ∧
    ScaledC1Interior KWOneSided419.rS1 k lam u) ↔
    ((u ∈ KWOneSided419.XlamS1 k lam ∧ ScaledC1Interior KWOneSided419.rS1 k lam u) ∧ Lm u = 0)
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

end KWLit
