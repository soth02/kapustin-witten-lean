import Carriers257
/-! Job 257 controls. C1 non-universality of the bound `R1t`; C2 carrier witnesses; C3 mutant carrier
`T³ × [0,∞)` (y-boundedness dropped) breaks the named step `r1t_vanishes_off_slab`; D-drop: dropping `hp`
from that step is refuted; R-FAIL: 248's `RealizeProp` is refuted on the faithful carriers. -/
noncomputable section
open Set Filter MeasureTheory

namespace KWMW257C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW257

/-- A nonzero state value. -/
theorem exists_state_ne : ∃ s : KWA1BackgroundInteraction.State, s ≠ 0 := exists_ne 0

/-- Evaluation point above the slab: `x = 0`, `y = 5`. -/
noncomputable def p0 : Point := fun i => if i = 3 then 5 else 0
/-- Field supported on the level `y = 5`. -/
noncomputable def u0 (s : KWA1BackgroundInteraction.State) : StateField := fun p => if p 3 = 5 then s else 0

theorem p0_off : p0 3 ∉ Icc (0:ℝ) 4 := by simp [p0]; norm_num
theorem p0_half : p0 ∈ halfSpace := by show (0:ℝ) < p0 3; simp [p0]

/-- C1 (compiled negation): the bound `R1t` is never the identity. -/
theorem c1_not_id (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) :
    KWMW248.R1t (D257 Lm Gm) ≠ LinearMap.id := by
  obtain ⟨s, hs⟩ := exists_state_ne
  intro h
  have h1 := congrArg (fun R : StateField →ₗ[ℝ] StateField => R (u0 s) p0) h
  simp only [LinearMap.id_apply] at h1
  rw [r1t_vanishes_off_slab Lm Gm (u0 s) p0 p0_off] at h1
  have : u0 s p0 = s := by simp [u0, p0]
  exact hs (by rw [← this, ← h1])

/-- C1 (conclusion level): negation of `r1t_universal` at the concrete carriers. -/
theorem c1_not_universal :
    ¬ ∀ R : StateField →ₗ[ℝ] StateField, ∃ Lm Gm, KWMW248.R1t (D257 Lm Gm) = R := by
  intro h
  obtain ⟨Lm, Gm, hR⟩ := h LinearMap.id
  exact c1_not_id Lm Gm hR

/-- R-FAIL (compiled negation): 248's `RealizeProp` (inversion on ALL of `halfSpace`) is false
on the faithful bounded carrier, for every `Lm`, `Gm`. -/
theorem realize_refuted (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) :
    ¬ RealizeProp257 Lm Gm := by
  obtain ⟨s, hs⟩ := exists_state_ne
  intro h
  have h1 := h (u0 s) p0 p0_half
  have h0 : (D257 Lm Gm).T ((D257 Lm Gm).ext (u0 s)) p0 = 0 := by
    simp only [D257, T257, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_neg p0_off]
  have : u0 s p0 = s := by simp [u0, p0]
  exact hs (by rw [← this, ← h1, h0])

/-- Evaluation point inside the slab (`x = 0`, `y = 1`). -/
noncomputable def p1 : Point := fun i => if i = 3 then 1 else 0
theorem p1_in : p1 3 ∈ Icc (0:ℝ) 4 := by simp [p1]

/-- D-drop (compiled negation): without `hp`, `r1t_vanishes_off_slab` is false (constant field, `y = 1`);
also shows the bound `R1t` is nonzero INSIDE the patch height range. -/
theorem drop_hp_refuted :
    ¬ ∀ (Lm : MState →ₗ[ℝ] MSource) (Gm : MSource →ₗ[ℝ] MState) (u : StateField) (p : Point),
      KWMW248.R1t (D257 Lm Gm) u p = 0 := by
  obtain ⟨s, hs⟩ := exists_state_ne
  intro h
  have h1 := h 0 0 (fun _ => s) p1
  have hc : chart (proj p1 p1_in) ∈ halfSpace := by
    show (0:ℝ) < chart (proj p1 p1_in) 3
    have h3 : ¬ ((3 : Fin 4) : ℕ) < 3 := by decide
    simp [chart, proj, p1, h3]
  simp only [KWMW248.R1t, KWMW248.R1m, LinearMap.comp_zero, sub_zero, LinearMap.comp_apply,
    LinearMap.id_apply, D257, T257, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos p1_in, ext257, extV,
    LinearMap.funLeft_apply, KWReal196.cutR, if_pos hc, one_smul] at h1
  exact hs h1

/-- C2 (non-vacuity witnesses): `0` lies in each carrier. -/
theorem zero_mem_Hmu (mu : ℝ) : (0 : MState) ∈ Hmu mu := by
  have hF : (fun p : Point => (rP p) ^ (-mu) • T257 (0 : MState) p) = fun _ => 0 := by
    funext p; simp
  refine ⟨?_, 0, le_refl 0, ?_, ?_⟩
  · simp only [hF]; exact differentiableOn_const 0
  · simp only [hF]; refine ⟨fun p _ => by simp, fun p _ q _ _ => ?_⟩; simp
  · intro i; simp only [hF, fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, smul_zero]
    refine ⟨fun p _ => by simp, fun p _ q _ _ => ?_⟩; simp

theorem testField_zero : TestField (fun _ => (0 : KWA1BackgroundInteraction.State)) :=
  ⟨contDiff_const, fun _ _ => rfl, 1, one_pos, fun _ _ => rfl⟩

theorem zero_mem_Xlam (lam : ℝ) : (0 : MState) ∈ Xlam lam := by
  refine ⟨fun _ _ => 0, fun _ => testField_zero, ?_, ?_⟩
  · simp
  · intro ε hε; exact ⟨0, fun n _ m _ => by simpa using hε⟩

theorem zero_mem_Kset (Lm : MState →ₗ[ℝ] MSource) (lam : ℝ) : (0 : MState) ∈ Kset Lm lam :=
  ⟨zero_mem_Xlam lam, map_zero Lm⟩

/-! C3 mutant: `M' = T³ × [0,∞)` (boundedness in `y` dropped). -/
abbrev MPt' : Type := (Fin 3 → AddCircle (1:ℝ)) × Set.Ici (0:ℝ)
noncomputable def chart' (m : MPt') : Point := fun i =>
  if h : (i : ℕ) < 3 then ((AddCircle.equivIco (1:ℝ) 0 (m.1 ⟨i, h⟩) : ℝ)) else (m.2 : ℝ)
noncomputable def proj' (p : Point) (h : p 3 ∈ Ici (0:ℝ)) : MPt' :=
  (fun j => ((p (Fin.castSucc j) : ℝ) : AddCircle (1:ℝ)), ⟨p 3, h⟩)
noncomputable def extV' (V : Type*) [AddCommGroup V] [Module ℝ V] : (Point → V) →ₗ[ℝ] (MPt' → V) :=
  (LinearMap.funLeft ℝ V chart').comp (KWReal196.cutR halfSpace (fun _ => (1 : ℝ)))
noncomputable def TV' (V : Type*) [AddCommGroup V] [Module ℝ V] : (MPt' → V) →ₗ[ℝ] (Point → V) where
  toFun v p := if h : p 3 ∈ Ici (0:ℝ) then v (proj' p h) else 0
  map_add' v w := by funext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := by funext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
noncomputable def Dmut : KWMW248.ModelMaps (MPt' → KWA1BackgroundInteraction.State) (MPt' → KWAlignedAugmentedSource.Value) :=
  ⟨extV' _, extV' _, TV' _, 0, 0⟩

theorem p0_ici : p0 3 ∈ Ici (0:ℝ) := by simp [p0]

theorem equivIco_zero : ((AddCircle.equivIco (1:ℝ) 0 (0 : AddCircle (1:ℝ))) : ℝ) = 0 := by
  have h := AddCircle.coe_equivIco_mk_apply (1:ℝ) (0:ℝ)
  simpa using h

theorem chart'_proj'_p0 : chart' (proj' p0 p0_ici) = p0 := by
  funext i; fin_cases i <;> simp [chart', proj', p0, equivIco_zero]

/-- C3 (compiled negation): on the y-unbounded mutant carrier the named step
`r1t_vanishes_off_slab` fails at `y = 5`. -/
theorem c3_step_breaks :
    ¬ ∀ (u : StateField) (p : Point), p 3 ∉ Icc (0:ℝ) 4 → KWMW248.R1t Dmut u p = 0 := by
  obtain ⟨s, hs⟩ := exists_state_ne
  intro h
  have h1 := h (u0 s) p0 p0_off
  simp only [KWMW248.R1t, KWMW248.R1m, Dmut, LinearMap.comp_zero, sub_zero, LinearMap.comp_apply,
    LinearMap.id_apply, TV', LinearMap.coe_mk, AddHom.coe_mk, dif_pos p0_ici, extV',
    LinearMap.funLeft_apply, chart'_proj'_p0, KWReal196.cutR, if_pos p0_half, one_smul] at h1
  have : u0 s p0 = s := by simp [u0, p0]
  rw [this] at h1
  split_ifs at h1 with hc
  · exact hs h1
  · exact hc (by convert p0_half using 1; exact chart'_proj'_p0)

end KWMW257C
