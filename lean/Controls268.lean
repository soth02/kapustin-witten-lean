import Nonvac268
/-! Job 268 controls: RealizeProp localisation (discovery row) and per-exported-theorem mutants. -/
noncomputable section
open Set Metric
open scoped Classical

namespace KWMW268C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW268W KWMW268N

/-- Local realization: `T (ext u) = u` on the chart cube (the 211 identity-chart transport). -/
theorem realize_local (k : ℕ) (u : StateField) (p : Point) (hp : p ∈ Q0box k) :
    T268 k (ext268 k u) p = u p := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, ext268, extV,
    LinearMap.comp_apply, LinearMap.funLeft_apply]
  rw [chart_proj k hp]
  have hh : p ∈ halfSpace := hp.2.1
  simp [KWReal196.cutR, if_pos hh]

/-- Discovery row: 248's global `RealizeProp` is FALSE for the local `T` (height-5 point). -/
theorem realize_global_fails (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) :
    ¬ RealizeProp268 k Lm Gm := by
  intro h
  obtain ⟨s, hs⟩ := exists_ne (0 : KWA1BackgroundInteraction.State)
  have hp : p5 ∈ halfSpace := by show (0:ℝ) < p5 3; rw [p5_3]; norm_num
  have e := h (fun _ => s) p5 hp
  have hoff : p5 ∉ Q0box k := fun hq => by linarith [hq.2.2, p5_3]
  have : (KWMW248.ModelMaps.T (D268 k Lm Gm)) ((KWMW248.ModelMaps.ext (D268 k Lm Gm)) (fun _ => s)) p5 = 0 :=
    TV_off k _ hoff
  rw [this] at e; exact hs e.symm

/-- Mutant for `M3_witness` (support-set swap): the witness is not domain data for `Ω' = {1 ≤ y}`. -/
theorem m3_support_mutant (lam : ℝ) :
    ¬ OrdinaryDomainData {p : Point | 1 ≤ p 3} lam wit := by
  intro h
  have hc : c0 ∉ {p : Point | 1 ≤ p 3} := by
    intro hc; have : c0 3 = 11/30 := by unfold c0; rw [if_pos rfl]
    simp only [mem_setOf_eq, this] at hc; norm_num at hc
  exact wit_nonzero (h.2.1 c0 c0_half hc)

/-- Mutant for the `y_near` case split used by `density_eq` / `wit_in_Xlam` (lower support bound swapped to
`y < 1/3`): refuted at the witness centre. -/
theorem q0_height_mutant : ¬ (∀ p, correctionValue wit p ≠ 0 → p 3 < 1/3) := by
  intro h
  have := h c0 wit_nonzero
  have e : c0 3 = 11/30 := by unfold c0; rw [if_pos rfl]
  rw [e] at this; norm_num at this

/-- C2 for `H_μ`: the zero element (with `C = 0`). -/
theorem zero_mem_Hmu (k : ℕ) (mu : ℝ) : (0 : MState k) ∈ Hmu k mu := by
  refine ⟨?_, 0, le_rfl, ?_, fun i => ?_⟩
  · simp only [map_zero, Pi.zero_apply, smul_zero]; exact differentiableOn_const 0
  · simp [C0Bound]
  · simp [C0Bound]

end KWMW268C

#print axioms KWMW268C.realize_local
#print axioms KWMW268C.realize_global_fails
#print axioms KWMW268C.m3_support_mutant
#print axioms KWMW268C.q0_height_mutant
#print axioms KWMW268C.zero_mem_Hmu
