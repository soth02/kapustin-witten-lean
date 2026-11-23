import Join443
import HordSameMapAlgebra869
open Set KWTargetPerturbation KWMW268 KWMW272 KWOneSided419 KWCut443 HordSameMapAlgebra869
set_option autoImplicit false
noncomputable section
namespace Input3SameSource

theorem bound_add {E : Type*} [NormedAddCommGroup E] {k : ℕ} {μ A B : ℝ} {f g : Point → E}
    (hf : C0BoundCut rS1 k μ A f) (hg : C0BoundCut rS1 k μ B g) :
    C0BoundCut rS1 k μ (A+B) (f+g) := by
  refine ⟨fun p hp => (norm_add_le ..).trans (add_le_add (hf.1 p hp) (hg.1 p hp)),?_⟩
  intro p hp q hq hd
  change ‖(f p+g p)-(f q+g q)‖ ≤ _
  rw [show (f p+g p)-(f q+g q)=(f p-f q)+(g p-g q) by abel,add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf.2 p hp q hq hd) (hg.2 p hp q hq hd))

theorem bound_congr {E : Type*} [NormedAddCommGroup E] {k : ℕ} {μ C : ℝ} {f g : Point → E}
    (h : EqOn f g (Qcut k)) (hg : C0BoundCut rS1 k μ C g) : C0BoundCut rS1 k μ C f :=
  ⟨fun p hp => (congrArg norm (h hp)).le.trans (hg.1 p hp),fun p hp q hq hd => by rw [h hp,h hq];exact hg.2 p hp q hq hd⟩

/-- Stability of the literal cut carrier, including the normalized Frechet derivative
on the open chart and all four directed cut-window derivative seminorms. -/
theorem cut_add {k : ℕ} {μ : ℝ} {u v : MState k} (hu : u∈HmuS1cut k μ) (hv : v∈HmuS1cut k μ) :
    u+v∈HmuS1cut k μ := by
  let W (x : MState k) : Point → KWA1BackgroundInteraction.State := fun p => rS1 (p 3)^(-μ) • T268 k x p
  have wsum : W (u+v)=W u+W v := by funext p;simp only [W,map_add,Pi.add_apply,smul_add]
  obtain ⟨hs,Du,A,hA,F,J⟩ := hu
  obtain ⟨ht,Dv,B,hB,G,K⟩ := hv
  change DifferentiableOn ℝ (W u) (Q0box k) at Du
  change DifferentiableOn ℝ (W v) (Q0box k) at Dv
  change C0BoundCut rS1 k (1/3) A (W u) at F
  change C0BoundCut rS1 k (1/3) B (W v) at G
  change ∀ i : Fin 4, C0BoundCut rS1 k (1/3) A (fun p => rS1 (p 3) • fderiv ℝ (W u) p (Pi.single i 1)) at J
  change ∀ i : Fin 4, C0BoundCut rS1 k (1/3) B (fun p => rS1 (p 3) • fderiv ℝ (W v) p (Pi.single i 1)) at K
  refine ⟨?_,?_⟩
  · rw [lift_add];exact hs.add ht
  · change DifferentiableOn ℝ (W (u+v)) (Q0box k) ∧
      ∃ C : ℝ, 0≤C ∧ C0BoundCut rS1 k (1/3) C (W (u+v)) ∧
      ∀ i : Fin 4, C0BoundCut rS1 k (1/3) C (fun p => rS1 (p 3) • fderiv ℝ (W (u+v)) p (Pi.single i 1))
    rw [wsum]
    refine ⟨Du.add Dv,A+B,add_nonneg hA hB,bound_add F G,?_⟩
    intro i
    apply bound_congr _ (bound_add (J i) (K i))
    intro p hp
    have h₁ := Du.differentiableAt ((Q0box_open k).mem_nhds hp.1)
    have h₂ := Dv.differentiableAt ((Q0box_open k).mem_nhds hp.1)
    change rS1 (p 3) • fderiv ℝ (fun y => W u y+W v y) p (Pi.single i 1) = _
    rw [fderiv_add h₁ h₂,ContinuousLinearMap.add_apply,smul_add]
    rfl

end Input3SameSource
