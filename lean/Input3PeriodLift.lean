import Input3PeriodRawExtraction
import Input3OriginalHmuOneSidedCut
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWHmu396
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Input3Period

theorem chart_height (k : ℕ) (m : MPt k) : chart k m 3=(m.2:ℝ) := by
  unfold chart;exact dif_neg (by decide)

theorem proj_chart (k : ℕ) (m : MPt k) (h : chart k m 3∈Icc (0:ℝ) 4) :
    proj k (chart k m) h=m := by
  apply Prod.ext
  · funext i
    change ((chart k m i.castSucc:ℝ):AddCircle (2*a k))=m.1 i
    simp only [chart,show i.castSucc.val<3 from i.isLt,dif_pos]
    exact (AddCircle.equivIco (2*a k) (-a k)).symm_apply_apply (m.1 i)
  · exact Subtype.ext (chart_height k m)

theorem lift_per (k : ℕ) (v : MState k) : PeriodicInterior k (lift k v) := by
  intro p hp i
  have he : (fun j => p j + (Pi.single i.castSucc (2*a k) : Point) j) =
      KWSeam449.shift k (Pi.single i 1) p := by
    funext l
    refine Fin.lastCases ?_ (fun j => ?_) l
    · change p (Fin.last 3)+(Pi.single i.castSucc (2*a k):Point) (Fin.last 3) = KWSeam449.shift k (Pi.single i 1) p 3
      rw [KWSeam449.shift_height,Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm,add_zero];rfl
    · simp only [KWSeam449.shift,show j.castSucc.val<3 from j.isLt,dif_pos]
      by_cases h : i=j
      · subst j;simp
      · simp [Pi.single_apply,h]
  rw [he,KWSeam449.lift_shift]

theorem IX_T {k : ℕ} (x : X k) : T268 k (IX k x)=Xchart k x := by
  obtain ⟨v,hv⟩ := mkH_surj x.val
  funext p
  by_cases hp : p∈Q0box k
  · change (if h : p∈Q0box k then IX k x (proj k p (Q0box_y h)) else 0)=_
    rw [dif_pos hp,IX_chart x hp]
  · change T268 k (IX k x) p=Tq k 0 x.val p
    rw [←hv,Tq_mk];exact (TV_off k (IX k x) hp).trans (TV_off k v.val hp).symm

/-- Every underlying original H representative agrees on the entire interior torus,
including points lying on the tangential chart seams. -/
theorem lift_rep {k : ℕ} (x : X k) (v : HmuSub k 0) (hv : mkH k 0 v=x.val) :
    EqOn (lift k v.val) (xRep x) Slab := by
  obtain ⟨hX,pX,eX,_⟩ := xRep_spec x
  apply rep_unique v.property.1.continuousOn hX.continuousOn (lift_per k v.val) pX
  intro p hp
  rw [KWC388.lift_eq_T268 k v.val hp,eX hp]
  change T268 k v.val p=Tq k 0 x.val p
  rw [←hv,Tq_mk]

theorem IX_interior {k : ℕ} (x : X k) (v : HmuSub k 0) (hv : mkH k 0 v=x.val)
    (m : MPt k) (hm : chart k m∈Slab) : IX k x m=v.val m := by
  have h := (lift_rep x v hv hm).symm
  change (if chart k m∈Slab then xRep x (chart k m) else 0)=_
  rw [if_pos hm,h,lift,dif_pos (show chart k m 3∈Icc (0:ℝ) 4 from ⟨hm.1.le,hm.2.le⟩),proj_chart]

theorem IX_lift {k : ℕ} (x : X k) : EqOn (lift k (IX k x)) (xRep x) Slab := by
  obtain ⟨v,hv⟩ := mkH_surj x.val
  apply EqOn.trans _ (lift_rep x v hv)
  intro p hp
  have hi : p 3∈Icc (0:ℝ) 4 := ⟨hp.1.le,hp.2.le⟩
  simp only [lift,dif_pos hi]
  apply IX_interior x v hv
  change 0<chart k _ 3 ∧ chart k _ 3<4
  rw [chart_height];exact hp

/-- The prescribed raw seam and face values realize the original quotient itself. -/
theorem IX_mem (k : ℕ) (x : X k) : IX k x∈HmuS k 0 := by
  obtain ⟨v,hv⟩ := mkH_surj x.val
  refine ⟨((xRep_spec x).1.differentiableOn (by simp)).congr (IX_lift x),?_⟩
  have he : T268 k (IX k x)=T268 k v.val := by
    rw [IX_T];change Tq k 0 x.val=_;rw [←hv,Tq_mk]
  have hmem := v.property.2
  unfold HmuG at *
  simp only [Set.mem_setOf_eq] at hmem ⊢
  simpa only [he] using hmem

theorem IX_class (k : ℕ) (x : X k) : mkH k 0 ⟨IX k x,IX_mem k x⟩=x.val := by
  apply Input3AllPeriodSeparation.hmu_eq_of_chart
  intro p hp;rw [Tq_mk];exact congrFun (IX_T x) p

theorem IX_cut (k : ℕ) (x : X k) : IX k x∈KWCut443.HmuS1cut k 0 :=
  Input3OneSidedCut.original_subset k 0 (IX_mem k x)

end Input3Period
