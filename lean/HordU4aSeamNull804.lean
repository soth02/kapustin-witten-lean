import Seam272

set_option autoImplicit false
noncomputable section
namespace HordU4aSeamNull804
open MeasureTheory Set

/-- The tangential torus seam of chart k: some tangential coordinate is an odd multiple of the half-width a k. -/
def seamSet (k : ℕ) : Set KWTargetPerturbation.Point :=
  ⋃ j : Fin 3, ⋃ n : ℤ, {x | x (Fin.castSucc j) = (2 * (n : ℝ) - 1) * KWMW268.a k}

theorem seamSet_null (k : ℕ) : volume (seamSet k) = 0 := by
  unfold seamSet
  refine measure_iUnion_null_iff.2 fun j => measure_iUnion_null_iff.2 fun n => ?_
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ => volume) (Fin.castSucc j) _

/-! Chart helpers, copied verbatim (statements and proofs, names qualified) from the 785 producer source
`work/parallel-kw/hord-u4acoord-785-eaafbf/src/HordR444CoordinateOperator785.lean:1171, 1181, 1258`. -/

theorem coe_chart_proj (k : ℕ) (p : KWTargetPerturbation.Point) (hp : p 3 ∈ Icc (0 : ℝ) 4)
    (j : Fin 3) :
    ((KWMW268.chart k (KWMW268.proj k p hp) (Fin.castSucc j) : ℝ) : AddCircle (2 * KWMW268.a k)) =
      ((p (Fin.castSucc j) : ℝ) : AddCircle (2 * KWMW268.a k)) := by
  have hj : ((Fin.castSucc j : Fin 4) : ℕ) < 3 := j.isLt
  have hcast : (⟨(Fin.castSucc j : ℕ), hj⟩ : Fin 3) = j := Fin.ext rfl
  simp only [KWMW268.chart, dif_pos hj, hcast, KWMW268.proj]
  exact (Equiv.symm_apply_apply (AddCircle.equivIco (2 * KWMW268.a k) (-KWMW268.a k))
    ((p (Fin.castSucc j) : ℝ) : AddCircle (2 * KWMW268.a k)))

theorem chart_proj_three (k : ℕ) (p : KWTargetPerturbation.Point) (hp : p 3 ∈ Icc (0 : ℝ) 4) :
    KWMW268.chart k (KWMW268.proj k p hp) 3 = p 3 := by
  have h3 : ¬ ((3 : Fin 4) : ℕ) < 3 := by decide
  simp [KWMW268.chart, dif_neg h3, KWMW268.proj]

theorem chart_castSucc_mem_Ico (k : ℕ) (m : KWMW268.MPt k) (j : Fin 3) :
    KWMW268.chart k m (Fin.castSucc j) ∈ Ico (-KWMW268.a k) (-KWMW268.a k + 2 * KWMW268.a k) := by
  have hj : ((Fin.castSucc j : Fin 4) : ℕ) < 3 := j.isLt
  have hcast : (⟨(Fin.castSucc j : ℕ), hj⟩ : Fin 3) = j := Fin.ext rfl
  simp only [KWMW268.chart, dif_pos hj, hcast]
  exact (AddCircle.equivIco (2 * KWMW268.a k) (-KWMW268.a k) (m.1 j)).2

theorem chart_proj_mem_Q0box_of_not_mem_seamSet (k : ℕ) (x : KWTargetPerturbation.Point)
    (hx : x ∈ KWMW272.Slab) (hx3 : x 3 ∈ Icc (0 : ℝ) 4) (hN : x ∉ seamSet k) :
    KWMW268.chart k (KWMW268.proj k x hx3) ∈ KWMW268.Q0box k := by
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hI := chart_castSucc_mem_Ico k (KWMW268.proj k x hx3) j
    refine ⟨lt_of_le_of_ne hI.1 fun heq => hN ?_, by linarith [hI.2]⟩
    have hc := coe_chart_proj k x hx3 j
    rw [← heq] at hc
    have h0 : ((x (Fin.castSucc j) - -KWMW268.a k : ℝ) : AddCircle (2 * KWMW268.a k)) = 0 := by
      rw [AddCircle.coe_sub, ← hc, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (2 * KWMW268.a k)).1 h0
    rw [zsmul_eq_mul] at hn
    refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨n, ?_⟩⟩
    show x (Fin.castSucc j) = (2 * (n : ℝ) - 1) * KWMW268.a k
    linear_combination -hn
  · rw [chart_proj_three]; exact hx.1
  · rw [chart_proj_three]; exact hx.2

end HordU4aSeamNull804
