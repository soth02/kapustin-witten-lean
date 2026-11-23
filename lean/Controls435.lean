import SeamMD435
import Controls422
/-! Job 435 controls. C1: a nonconstant family (in `n` and in `p`, derivative sequence nonconstant) meets every
hypothesis of `seam_limit_2d_face` jointly. C2: dropping seam differentiability of the members is refuted by the
422 vee `KWSeam422.vee` lifted to 2-D (`p ↦ vee (p 0)`). -/
noncomputable section
open Set Filter Topology

namespace KWSeam435C
open KWSeam435 KWSeam422 KWSeam422.Controls

/-- C1 family: `f n p = p 0 + p 1 / (n+1)`, limit `g p = p 0`, seam `p 0 = 0`. -/
def fam (n : ℕ) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj 0 + (1 / ((n:ℝ) + 1)) • ContinuousLinearMap.proj 1

theorem fam_tendsto : Tendsto fam atTop (𝓝 (ContinuousLinearMap.proj 0)) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat.smul_const
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)).const_add
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
  rw [zero_smul, add_zero] at h
  exact h

/-- **C1**: every hypothesis of `seam_limit_2d_face` holds jointly for the nonconstant family, and the family is
nonconstant (`fam 0 ≠ fam 1` at the point `e_1`). -/
theorem C1_face_sat :
    (∀ n, DifferentiableOn ℝ (fun p => fam n p) univ) ∧
      UniformCauchySeqOn (fun n => fderiv ℝ (fun p => fam n p)) atTop (univ \ {p : Fin 2 → ℝ | p 0 = 0}) ∧
      (∀ x ∈ (univ : Set (Fin 2 → ℝ)), Tendsto (fun n => fam n x) atTop (𝓝 (x 0))) ∧
      fam 0 (Pi.single 1 1) ≠ fam 1 (Pi.single 1 1) := by
  refine ⟨fun n => (fam n).differentiableOn, ?_, fun x _ => ?_, ?_⟩
  · have e : (fun n => fderiv ℝ (fun p => fam n p)) = fun n _ => fam n := by
      funext n p; exact (fam n).fderiv
    rw [e]
    exact (fam_tendsto.tendstoUniformlyOn_const _).uniformCauchySeqOn
  · have := ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto _).comp fam_tendsto
    simpa using this
  · simp [fam]

/-- C1 consumed: the face lemma applies to the C1 family. -/
theorem C1_face_applies : DifferentiableOn ℝ (fun p : Fin 2 → ℝ => p 0) univ := by
  obtain ⟨h1, h2, h3, -⟩ := C1_face_sat
  exact (seam_limit_2d_face isOpen_univ 0 (fun n p => fam n p) (fun p => p 0) h1 h2 h3).1

/-- Mutant of `seam_limit_2d_face` with seam differentiability of the members dropped (off-seam only). -/
def MutFace : Prop :=
  ∀ (f : ℕ → (Fin 2 → ℝ) → ℝ) (g : (Fin 2 → ℝ) → ℝ),
    (∀ n, DifferentiableOn ℝ (f n) (univ \ {p | p 0 = 0})) →
    UniformCauchySeqOn (fun n => fderiv ℝ (f n)) atTop (univ \ {p : Fin 2 → ℝ | p 0 = 0}) →
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → DifferentiableOn ℝ g univ

/-- **C2**: the mutant is false; witness the constant lifted vee family `p ↦ vee (p 0)`. -/
theorem C2_drop_seam_diff : ¬ MutFace := by
  intro H
  have hoff : DifferentiableOn ℝ (fun p : Fin 2 → ℝ => vee (p 0)) (univ \ {p | p 0 = 0}) := by
    intro p hp
    have hx0 : p 0 ≠ 0 := hp.2
    have hv : DifferentiableAt ℝ vee (p 0) := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · exact (glue_hasDerivAt_left h (hasDerivAt_id (p 0)).neg).differentiableAt
      · exact (glue_hasDerivAt_right h (hasDerivAt_id (p 0))).differentiableAt
    exact (hv.comp p (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt).differentiableWithinAt
  have hc : UniformCauchySeqOn (fun (_ : ℕ) => fderiv ℝ (fun p : Fin 2 → ℝ => vee (p 0))) atTop
      (univ \ {p : Fin 2 → ℝ | p 0 = 0}) := by
    rw [Metric.uniformCauchySeqOn_iff]
    exact fun ε hε => ⟨0, fun _ _ _ _ _ _ => by simpa using hε⟩
  have hD := H (fun _ => fun p => vee (p 0)) (fun p => vee (p 0)) (fun _ => hoff) hc (fun _ => tendsto_const_nhds)
  have h0 : DifferentiableAt ℝ (fun p : Fin 2 → ℝ => vee (p 0)) 0 := hD.differentiableAt (univ_mem' fun _ => trivial)
  have hl : DifferentiableAt ℝ (fun t : ℝ => (Pi.single 0 t : Fin 2 → ℝ)) 0 :=
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).differentiableAt
  have hcomp := (show DifferentiableAt ℝ (fun p : Fin 2 → ℝ => vee (p 0)) (Pi.single 0 (0:ℝ)) by
    simpa using h0).comp (0:ℝ) hl
  exact vee_not_diff (by simpa [Function.comp_def] using hcomp)

end KWSeam435C
