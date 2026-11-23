import Descent365
import Input3PeriodCarriers

open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodRealization

/-- The raw torus state uses the literal Ico chart and zero raw height faces. -/
noncomputable def raw (k : ℕ) (U : Point → St) : MState k := fun m =>
  if (m.2 : ℝ) ∈ Ioo 0 4 then U (chart k m) else 0

theorem chart_height {k : ℕ} (m : MPt k) : chart k m 3 = (m.2 : ℝ) := rfl

theorem coordinate_periodic {k : ℕ} (U : Point → St) (hU : KWGraph545.PeriodicInterior k U)
    (p : Point) (hp : p ∈ Slab) (i : Fin 3) :
    Function.Periodic (fun x : ℝ => U (Function.update p i.castSucc x)) (2 * a k) := by
  intro x
  have h := hU (Function.update p i.castSucc x) (KWX4Membership365.update_slab p hp i x) i
  have he : (fun j => (Function.update p i.castSucc x) j +
      (Pi.single i.castSucc (2 * a k) : Point) j) =
      Function.update p i.castSucc (x + 2 * a k) := by
    funext j
    by_cases hj : j = i.castSucc
    · subst j; simp
    · simp [Function.update_of_ne hj, Pi.single_apply, hj, Ne.symm hj]
  rw [he] at h
  exact h

theorem coordinate_quotient_eq {k : ℕ} (U : Point → St)
    (hU : KWGraph545.PeriodicInterior k U) (p : Point) (hp : p ∈ Slab)
    (i : Fin 3) (x y : ℝ) (he : (x : AddCircle (2 * a k)) = (y : AddCircle (2 * a k))) :
    U (Function.update p i.castSucc x) = U (Function.update p i.castSucc y) := by
  exact congrArg (coordinate_periodic U hU p hp i).lift he

theorem chart_proj_coe (k : ℕ) (p : Point) (hy : p 3 ∈ Icc (0 : ℝ) 4) (i : Fin 3) :
    ((chart k (proj k p hy) i.castSucc : ℝ) : AddCircle (2 * a k)) =
      (p i.castSucc : AddCircle (2 * a k)) := by
  dsimp only [chart, proj]
  simp only [show i.castSucc.val < 3 from i.isLt, dite_true]
  change (((AddCircle.equivIco (2 * a k) (-a k)
    (p i.castSucc : AddCircle (2 * a k)) : Ico (-a k) (-a k + 2 * a k)) : ℝ) :
      AddCircle (2 * a k)) = _
  exact (AddCircle.equivIco (2 * a k) (-a k)).symm_apply_apply _

/-- Agreement includes all tangential walls, edges and corners of the open slab. -/
theorem chart_proj_value {k : ℕ} (U : Point → St) (hU : KWGraph545.PeriodicInterior k U)
    (p : Point) (hp : p ∈ Slab) (hy : p 3 ∈ Icc (0 : ℝ) 4) :
    U (chart k (proj k p hy)) = U p := by
  let q := chart k (proj k p hy)
  let p1 := Function.update p (0 : Fin 4) (q 0)
  let p2 := Function.update p1 (1 : Fin 4) (q 1)
  let p3 := Function.update p2 (2 : Fin 4) (q 2)
  have hp1 : p1 ∈ Slab := KWX4Membership365.update_slab p hp 0 (q 0)
  have hp2 : p2 ∈ Slab := KWX4Membership365.update_slab p1 hp1 1 (q 1)
  have e1 : U p1 = U p := by
    have h := coordinate_quotient_eq U hU p hp 0 (q 0) (p 0) (chart_proj_coe k p hy 0)
    change U p1 = U (Function.update p (0 : Fin 4) (p 0)) at h
    exact h.trans (congrArg U (Function.update_eq_self 0 p))
  have e2 : U p2 = U p1 := by
    have h := coordinate_quotient_eq U hU p1 hp1 1 (q 1) (p1 1)
      (by simpa [p1] using chart_proj_coe k p hy 1)
    change U p2 = U (Function.update p1 (1 : Fin 4) (p1 1)) at h
    exact h.trans (congrArg U (Function.update_eq_self 1 p1))
  have e3 : U p3 = U p2 := by
    have h := coordinate_quotient_eq U hU p2 hp2 2 (q 2) (p2 2)
      (by simpa [p2, p1] using chart_proj_coe k p hy 2)
    change U p3 = U (Function.update p2 (2 : Fin 4) (p2 2)) at h
    exact h.trans (congrArg U (Function.update_eq_self 2 p2))
  have he : p3 = q := by
    funext j
    fin_cases j <;> simp [p3, p2, p1, q, chart_height, proj]
  change U q = U p
  rw [← he]
  exact e3.trans (e2.trans e1)

theorem lift_raw {k : ℕ} (U : Point → St) (hU : KWGraph545.PeriodicInterior k U) :
    EqOn (lift k (raw k U)) U Slab := by
  intro p hp
  have hy : p 3 ∈ Icc (0 : ℝ) 4 := ⟨hp.1.le, hp.2.le⟩
  rw [lift, dif_pos hy]
  change (if p 3 ∈ Ioo 0 4 then U (chart k (proj k p hy)) else 0) = U p
  rw [if_pos ((KWX4Membership365.slab_height p).mp hp)]
  exact chart_proj_value U hU p hp hy

theorem T_raw (k : ℕ) (U : Point → St) : EqOn (T268 k (raw k U)) U (Q0box k) := by
  classical
  intro p hp
  change (if h : p ∈ Q0box k then raw k U (proj k p (Q0box_y h)) else 0) = U p
  rw [dif_pos hp]
  change (if p 3 ∈ Ioo 0 4 then U (chart k (proj k p (Q0box_y hp))) else 0) = U p
  rw [if_pos (show p 3 ∈ Ioo (0 : ℝ) 4 from hp.2)]
  rw [KWMW268N.chart_proj k hp]

theorem raw_lower (k : ℕ) (U : Point → St) (x : Fin 3 → AddCircle (2 * a k)) :
    raw k U (x, ⟨0, by norm_num⟩) = 0 := by simp [raw]

theorem raw_upper (k : ℕ) (U : Point → St) (x : Fin 3 → AddCircle (2 * a k)) :
    raw k U (x, ⟨4, by norm_num⟩) = 0 := by simp [raw]


end Input3AllPeriodRealization
