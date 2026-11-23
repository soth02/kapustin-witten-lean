import Input3PeriodicSliceGeometry

open KWTargetPerturbation Set
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3OriginalProjectors (band)
open Input3FiniteChart (Space)
open KWFmu370 (St)
set_option autoImplicit false
noncomputable section
namespace Input3PeriodicHolder

theorem pt_closed {z : Space} (hz : Closed z) {s : ℝ} (hs : s∈band) : ClosedCell (pt z s) := by
  exact ⟨(pt_slab z s).2 hs,by simpa only [pt,Fin.snoc_castSucc] using hz⟩

theorem shift_diff {g h : Space → St} (hg : Periodic g) (hh : Periodic h) (v : Space) :
    Periodic (fun z => g (z+v)-h z) := by
  intro z i
  change g (z+Pi.single i 6+v)-h (z+Pi.single i 6)=g (z+v)-h z
  rw [show z+Pi.single i 6+v=z+v+Pi.single i 6 by abel,hg,hh]

theorem update_shift (r : Space) (j : Fin 3) (a d : ℝ) :
    Function.update r j (a+d) = Function.update r j a + Pi.single j d := by
  funext k
  by_cases h : k=j
  · subst k; simp
  · simp [Function.update_of_ne h,Pi.single_eq_of_ne h]

theorem update_dist (r : Space) (j : Fin 3) (u v s : ℝ) :
    dist (pt (Function.update r j u) s) (pt (Function.update r j v) s) ≤ |u-v| := by
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change dist s s ≤ |u-v|
    simpa only [dist_self] using abs_nonneg (u-v)
  · simp only [pt,Fin.snoc_castSucc]
    by_cases h : k=j
    · subst k; simp [Real.dist_eq]
    · simp [Function.update_of_ne h]

theorem update_closed (r : Space) (hr : Closed r) (j : Fin 3) (a : ℝ) (ha : a∈Icc (-3:ℝ) 3) :
    Closed (Function.update r j a) := by
  intro k
  by_cases hkj : k=j
  · subst k; simpa only [Function.update_self] using abs_le.mpr ha
  · simpa only [Function.update_of_ne hkj] using hr k

theorem update_increment {U : Point → St} (hc : ContinuousOn U KWMW272.Slab)
    {C : ℝ} (hC : 0≤C) (h : KWFprime255.RhoBound C U)
    (r : Space) (hr : Closed r) {s : ℝ} (hs : s∈band) (j : Fin 3) (d : ℝ) (hd : |d|≤s/2)
    (a : ℝ) (ha : a∈Icc (-3:ℝ) 3) (b : ℝ) (hb : b∈Icc (-3:ℝ) 3) (hab : |a-b|≤|d|) :
    ‖U (pt (Function.update r j a) s)-U (pt (Function.update r j b) s)‖≤C*(|d|/s)^(1/3:ℝ) := by
  let p := pt (Function.update r j a) s
  let q := pt (Function.update r j b) s
  have hdist : dist p q ≤ |d| := (update_dist r j a b s).trans hab
  have hstep := closed_increment hc hC h (p:=p) (q:=q) (pt_closed (update_closed r hr j a ha) hs)
    (pt_closed (update_closed r hr j b hb) hs) (hdist.trans hd)
  have hs0 : 0 ≤ s := hs.1.le
  have hratio : dist p q /s ≤ |d|/s := div_le_div_of_nonneg_right hdist hs0
  exact hstep.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (show 0≤dist p q from dist_nonneg) hs0)
    hratio (by norm_num : 0≤(1/3:ℝ))) hC)

theorem reduced_horizontal {U : Point → St} (hc : ContinuousOn U KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 U) {C : ℝ} (hC : 0≤C) (h : KWFprime255.RhoBound C U)
    (r : Space) (hr : Closed r) {s : ℝ} (hs : s∈band) (j : Fin 3) (d : ℝ) (hd : |d|≤s/2) :
    ‖U (pt r s)-U (pt (r+Pi.single j d) s)‖ ≤ 2*(C*(|d|/s)^(1/3:ℝ)) := by
  let g : Space → St := fun x => U (pt x s)
  have hg : Periodic g := slice_periodic hp hs
  let f := fun a : ℝ => g (Function.update r j a)
  have hfp : Function.Periodic f 6 := fun a => by
    change g (Function.update r j (a+6))=_
    rw [update_shift r j a 6,hg]
  have h2 : |d|≤2 := by linarith [hs.2]
  have epos : 0≤C*(|d|/s)^(1/3:ℝ) := mul_nonneg hC (Real.rpow_nonneg (div_nonneg (abs_nonneg d) hs.1.le) _)
  have hh := arc (f:=f) (d:=|d|) (E:=C*(|d|/s)^(1/3:ℝ)) hfp epos h2
    (update_increment hc hC h r hr hs j d hd) (u:=r j) (v:=r j+d) (abs_le.mp (hr j)) (by simp)
  dsimp only [f] at hh
  rw [update_shift r j (r j) d,Function.update_eq_self] at hh
  exact hh

theorem translate_bound {g : Space → St} (hg : Periodic g) (v : Space) (E : ℝ)
    (H : ∀ r, Closed r → ‖g r-g (r+v)‖≤E) (z : Space) : ‖g (z+v)-g z‖≤E := by
  obtain ⟨r,hr,he⟩ := reduce (shift_diff hg hg v) z
  have eqnorm : ‖g (r+v)-g r‖ = ‖g (z+v)-g z‖ :=
    congrArg (fun w : St => ‖w‖) he
  exact eqnorm.symm.le.trans ((norm_sub_rev (g (r+v)) (g r)).le.trans (H r hr))

theorem horizontal_increment {U : Point → St} (hc : ContinuousOn U KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 U) {C : ℝ} (hC : 0≤C) (h : KWFprime255.RhoBound C U)
    (z : Space) {s : ℝ} (hs : s∈band) (j : Fin 3) (d : ℝ) (hd : |d|≤s/2) :
    ‖U (pt (z+Pi.single j d) s)-U (pt z s)‖ ≤ 2*C*(|d|/s)^(1/3:ℝ) := by
  have hh := translate_bound (g:=fun x => U (pt x s)) (slice_periodic hp hs) (Pi.single j d)
    (2*(C*(|d|/s)^(1/3:ℝ))) (fun r hr => reduced_horizontal hc hp hC h r hr hs j d hd) z
  exact hh.trans_eq ((mul_assoc (2:ℝ) C ((|d|/s)^(1/3:ℝ))).symm)

theorem vertical_increment {U : Point → St} (hc : ContinuousOn U KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 U) {C : ℝ} (hC : 0≤C) (h : KWFprime255.RhoBound C U)
    (z : Space) {s t : ℝ} (hs : s∈band) (ht : t∈band) (hd : |s-t|≤s/2) :
    ‖U (pt z s)-U (pt z t)‖ ≤ C*(|s-t|/s)^(1/3:ℝ) := by
  have per : Periodic (fun z => U (pt z s)-U (pt z t)) :=
    fun z i => congrArg₂ (·-·) (slice_periodic hp hs z i) (slice_periodic hp ht z i)
  obtain ⟨r,hr,he⟩ := reduce per z
  change U (pt r s)-U (pt r t)=U (pt z s)-U (pt z t) at he
  rw [←he]
  have hw := Input3OriginalProjectors.dist_same r s t
  simpa only [hw,pt_height] using closed_increment hc hC h (pt_closed hr hs) (pt_closed hr ht)
    (by rw [hw,pt_height]; exact hd)

end Input3PeriodicHolder
