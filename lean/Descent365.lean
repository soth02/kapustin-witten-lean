import XprimeU1

noncomputable section
set_option autoImplicit false
namespace KWX4Membership365
open Set
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370

/-- The raw torus state uses the literal Ico chart and zero raw height faces. -/
noncomputable def raw (U : Point → St) : MState 0 := fun m =>
  if (m.2 : ℝ) ∈ Ioo 0 4 then U (chart 0 m) else 0

theorem chart_height (m : MPt 0) : chart 0 m 3 = (m.2 : ℝ) := rfl

theorem update_slab (p : Point) (hp : p ∈ Slab) (i : Fin 3) (x : ℝ) :
    Function.update p i.castSucc x ∈ Slab := by
  have hi : (3 : Fin 4) ≠ i.castSucc := (ne_of_lt i.castSucc_lt_last).symm
  simpa only [Slab, mem_setOf_eq, Function.update_of_ne hi] using hp

theorem coordinate_periodic (U : Point → St) (hU : KWGraph545.PeriodicInterior 0 U)
    (p : Point) (hp : p ∈ Slab) (i : Fin 3) :
    Function.Periodic (fun x : ℝ => U (Function.update p i.castSucc x)) (2 * a 0) := by
  intro x
  have h := hU (Function.update p i.castSucc x) (update_slab p hp i x) i
  have he : (fun j => (Function.update p i.castSucc x) j +
      (Pi.single i.castSucc (2 * a 0) : Point) j) =
      Function.update p i.castSucc (x + 2 * a 0) := by
    funext j
    by_cases hj : j = i.castSucc
    · subst j; simp
    · simp [Function.update_of_ne hj, Pi.single_apply, hj, Ne.symm hj]
  rw [he] at h
  exact h

theorem coordinate_quotient_eq (U : Point → St)
    (hU : KWGraph545.PeriodicInterior 0 U) (p : Point) (hp : p ∈ Slab)
    (i : Fin 3) (x y : ℝ) (he : (x : AddCircle (2 * a 0)) = (y : AddCircle (2 * a 0))) :
    U (Function.update p i.castSucc x) = U (Function.update p i.castSucc y) := by
  exact congrArg (coordinate_periodic U hU p hp i).lift he

theorem chart_proj_coe (p : Point) (hy : p 3 ∈ Icc (0 : ℝ) 4) (i : Fin 3) :
    ((chart 0 (proj 0 p hy) i.castSucc : ℝ) : AddCircle (2 * a 0)) =
      (p i.castSucc : AddCircle (2 * a 0)) := by
  dsimp only [chart, proj]
  simp only [show i.castSucc.val < 3 from i.isLt, dite_true]
  change (((AddCircle.equivIco (2 * a 0) (-a 0)
    (p i.castSucc : AddCircle (2 * a 0)) : Ico (-a 0) (-a 0 + 2 * a 0)) : ℝ) :
      AddCircle (2 * a 0)) = _
  exact (AddCircle.equivIco (2 * a 0) (-a 0)).symm_apply_apply _

/-- Agreement includes all tangential walls, edges and corners of the open slab. -/
theorem chart_proj_value (U : Point → St) (hU : KWGraph545.PeriodicInterior 0 U)
    (p : Point) (hp : p ∈ Slab) (hy : p 3 ∈ Icc (0 : ℝ) 4) :
    U (chart 0 (proj 0 p hy)) = U p := by
  let q := chart 0 (proj 0 p hy)
  let p1 := Function.update p (0 : Fin 4) (q 0)
  let p2 := Function.update p1 (1 : Fin 4) (q 1)
  let p3 := Function.update p2 (2 : Fin 4) (q 2)
  have hp1 : p1 ∈ Slab := update_slab p hp 0 (q 0)
  have hp2 : p2 ∈ Slab := update_slab p1 hp1 1 (q 1)
  have e1 : U p1 = U p := by
    have h := coordinate_quotient_eq U hU p hp 0 (q 0) (p 0) (chart_proj_coe p hy 0)
    change U p1 = U (Function.update p (0 : Fin 4) (p 0)) at h
    exact h.trans (congrArg U (Function.update_eq_self 0 p))
  have e2 : U p2 = U p1 := by
    have h := coordinate_quotient_eq U hU p1 hp1 1 (q 1) (p1 1)
      (by simpa [p1] using chart_proj_coe p hy 1)
    change U p2 = U (Function.update p1 (1 : Fin 4) (p1 1)) at h
    exact h.trans (congrArg U (Function.update_eq_self 1 p1))
  have e3 : U p3 = U p2 := by
    have h := coordinate_quotient_eq U hU p2 hp2 2 (q 2) (p2 2)
      (by simpa [p2, p1] using chart_proj_coe p hy 2)
    change U p3 = U (Function.update p2 (2 : Fin 4) (p2 2)) at h
    exact h.trans (congrArg U (Function.update_eq_self 2 p2))
  have he : p3 = q := by
    funext j
    fin_cases j <;> simp [p3, p2, p1, q, chart_height, proj]
  change U q = U p
  rw [← he]
  exact e3.trans (e2.trans e1)

theorem slab_height (p : Point) : p ∈ Slab ↔ p 3 ∈ Ioo (0 : ℝ) 4 := Iff.rfl

theorem lift_raw (U : Point → St) (hU : KWGraph545.PeriodicInterior 0 U) :
    EqOn (lift 0 (raw U)) U Slab := by
  intro p hp
  have hy : p 3 ∈ Icc (0 : ℝ) 4 := ⟨hp.1.le, hp.2.le⟩
  rw [lift, dif_pos hy]
  change (if p 3 ∈ Ioo 0 4 then U (chart 0 (proj 0 p hy)) else 0) = U p
  rw [if_pos ((slab_height p).mp hp)]
  exact chart_proj_value U hU p hp hy

theorem T_raw (U : Point → St) : EqOn (T268 0 (raw U)) U (Q0box 0) := by
  classical
  intro p hp
  change (if h : p ∈ Q0box 0 then raw U (proj 0 p (Q0box_y h)) else 0) = U p
  rw [dif_pos hp]
  change (if p 3 ∈ Ioo 0 4 then U (chart 0 (proj 0 p (Q0box_y hp))) else 0) = U p
  rw [if_pos (show p 3 ∈ Ioo (0 : ℝ) 4 from hp.2)]
  rw [KWMW268N.chart_proj 0 hp]

theorem raw_lower (U : Point → St) (x : Fin 3 → AddCircle (2 * a 0)) :
    raw U (x, ⟨0, by norm_num⟩) = 0 := by simp [raw]

theorem raw_upper (U : Point → St) (x : Fin 3 → AddCircle (2 * a 0)) :
    raw U (x, ⟨4, by norm_num⟩) = 0 := by simp [raw]

/-- Source-pinned scale check: the floor-side ratio is exactly one. -/
theorem ratio_floor {y : ℝ} (h0 : 0 < y) (h2 : y ≤ 2) : rS y / y = 1 := by
  rw [rS_lo h2, div_self h0.ne']

/-- Source-pinned scale check: the regular-lid ratio tends to zero, not one. -/
theorem ratio_regular {y : ℝ} (h3 : 3 ≤ y) : rS y / y = (4 - y) / y := by
  rw [rS_hi h3]

theorem ratio_lid : rS 4 / 4 = 0 := by rw [ratio_regular (by norm_num)]; norm_num

end KWX4Membership365
