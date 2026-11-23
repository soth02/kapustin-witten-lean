import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option autoImplicit false

open Metric
open scoped ContDiff

namespace Input2TypeKProfileB557

/-- The meridian point `(√(1 - b²), 0, b)` has norm one for `|b| ≤ 1`. -/
theorem meridian_norm (b : ℝ) (hb : b ^ 2 ≤ 1) :
    ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sqrt (1 - b ^ 2), 0, b]‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (by linarith)]
  simp

/-- The meridian map is smooth at every `b` with `b² ≠ 1`. -/
theorem meridian_contDiffAt (b : ℝ) (hb : 1 - b ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞
      (fun t : ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sqrt (1 - t ^ 2), 0, t]) b := by
  rw [contDiffAt_piLp]
  intro i
  fin_cases i
  · simp only [WithLp.equiv_symm_pi_apply]
    exact ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hb)
  · simp only [WithLp.equiv_symm_pi_apply]
    exact contDiffAt_const
  · simp only [WithLp.equiv_symm_pi_apply]
    exact contDiffAt_id

theorem typek_meridian_cutoff
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        f (n : EuclideanSpace ℝ (Fin 3))) ⊆
      {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) ∧
          (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) < 1}) :
    ∃ v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3),
      ContDiff ℝ ∞ v ∧ tsupport v ⊆ Set.Ioo 0 1 ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ b ∈ tsupport v, δ ≤ 1 - b ^ 2) ∧
      ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        v b = f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sqrt (1 - b ^ 2), 0, b]) := by
  -- the band image of the sphere tsupport, with the point 1/2 added (avoids an empty case)
  set T := tsupport (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        f (n : EuclideanSpace ℝ (Fin 3))) with hT
  set K : Set ℝ := insert (1 / 2 : ℝ)
    ((fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) '' T) with hK
  have hTc : IsCompact T := (isClosed_tsupport _).isCompact
  have hcoord : Continuous (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hKc : IsCompact K := (hTc.image hcoord).insert _
  have hKne : K.Nonempty := ⟨1 / 2, Set.mem_insert _ _⟩
  have hKsub : ∀ x ∈ K, 0 < x ∧ x < 1 := by
    intro x hx
    rcases hx with rfl | ⟨n, hn, rfl⟩
    · constructor <;> norm_num
    · exact hfs hn
  set a := sInf K with ha_def
  set c := sSup K with hc_def
  have haK : a ∈ K := hKc.sInf_mem hKne
  have hcK : c ∈ K := hKc.sSup_mem hKne
  have hale : ∀ x ∈ K, a ≤ x := fun x hx => csInf_le hKc.bddBelow hx
  have hcge : ∀ x ∈ K, x ≤ c := fun x hx => le_csSup hKc.bddAbove hx
  have ha0 : 0 < a := (hKsub a haK).1
  have hc1 : c < 1 := (hKsub c hcK).2
  have hac : a ≤ c := (hale _ (Set.mem_insert _ _)).trans (hcge _ (Set.mem_insert _ _))
  set ε := min a (1 - c) / 2 with hε_def
  have hε0 : 0 < ε := by
    have : 0 < min a (1 - c) := lt_min ha0 (by linarith)
    rw [hε_def]; linarith
  have hεa : ε ≤ a / 2 := by
    have : min a (1 - c) ≤ a := min_le_left _ _
    rw [hε_def]; linarith
  have hεc : ε ≤ (1 - c) / 2 := by
    have : min a (1 - c) ≤ 1 - c := min_le_right _ _
    rw [hε_def]; linarith
  -- the bump function, equal to one on [a - ε/2, c + ε/2], supported in [a - ε, c + ε]
  let χ : ContDiffBump ((a + c) / 2) :=
    ⟨(c - a) / 2 + ε / 2, (c - a) / 2 + ε, by linarith, by linarith⟩
  have hχin : χ.rIn = (c - a) / 2 + ε / 2 := rfl
  have hχout : χ.rOut = (c - a) / 2 + ε := rfl
  have hχts : tsupport χ = closedBall ((a + c) / 2) ((c - a) / 2 + ε) := by
    rw [χ.tsupport_eq, hχout]
  have hball : ∀ b ∈ closedBall ((a + c) / 2) ((c - a) / 2 + ε),
      0 < a - ε ∧ a - ε ≤ b ∧ b ≤ c + ε ∧ c + ε < 1 := by
    intro b hb
    rw [mem_closedBall, Real.dist_eq, abs_le] at hb
    refine ⟨by linarith, by linarith [hb.1], by linarith [hb.2], by linarith⟩
  set P : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun t => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sqrt (1 - t ^ 2), 0, t] with hP
  refine ⟨fun b => χ b • f (P b), ?_, ?_, ?_, ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro b
    by_cases hb : b ∈ tsupport χ
    · rw [hχts] at hb
      obtain ⟨h1, h2, h3, h4⟩ := hball b hb
      have hb2 : 1 - b ^ 2 ≠ 0 := by nlinarith
      exact χ.contDiffAt.smul (hf.contDiffAt.comp b (meridian_contDiffAt b hb2))
    · have hv : b ∉ tsupport (fun b => χ b • f (P b)) :=
        fun h => hb (tsupport_smul_subset_left _ _ h)
      rw [not_mem_tsupport_iff_eventuallyEq] at hv
      exact (contDiffAt_const (c := (0 : EuclideanSpace ℂ (Fin 8 × Fin 3)))).congr_of_eventuallyEq
        hv
  · -- support
    intro b hb
    have hb' := hball b (hχts ▸ tsupport_smul_subset_left _ _ hb)
    exact ⟨by linarith [hb'.1, hb'.2.1], by linarith [hb'.2.2.1, hb'.2.2.2]⟩
  · -- margin
    refine ⟨1 - (c + ε) ^ 2, ?_, ?_⟩
    · nlinarith
    · intro b hb
      obtain ⟨h1, h2, h3, h4⟩ := hball b (hχts ▸ tsupport_smul_subset_left _ _ hb)
      nlinarith
  · -- the pointwise identity on (0, 1)
    intro b hb
    obtain ⟨hb0, hb1⟩ := hb
    by_cases hin : b ∈ closedBall ((a + c) / 2) χ.rIn
    · simp only [χ.one_of_mem_closedBall hin, one_smul, hP]
    · have hnorm : ‖P b‖ = 1 := meridian_norm b (by nlinarith)
      have hPb2 : (P b) (2 : Fin 3) = b := by
        simp [hP, WithLp.equiv_symm_pi_apply]
      let n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨P b, by simpa using hnorm⟩
      have hnT : n ∉ T := by
        intro hnT
        have hbK : b ∈ K := Set.mem_insert_of_mem _ ⟨n, hnT, hPb2⟩
        apply hin
        rw [mem_closedBall, Real.dist_eq, abs_le, hχin]
        have := hale b hbK
        have := hcge b hbK
        constructor <;> linarith
      have hf0 : f (P b) = 0 := image_eq_zero_of_nmem_tsupport (f := fun n :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => f (n : EuclideanSpace ℝ (Fin 3))) hnT
      show χ b • f (P b) = f (P b)
      rw [hf0, smul_zero]

end Input2TypeKProfileB557
