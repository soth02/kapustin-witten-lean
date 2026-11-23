import Input3FiniteMaskBounds
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370
open Input3AllPeriodSeparation (Label Space periodic_slice)
open Input3OriginalProjectors (band slice_cont)
open Input3AllPeriod (horizontal)
open Input3PhysicalKernel (pt pt_height)
open Input3ContinuousWindow (box window)
open Input3SourceModes (coord)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3MaskedJets

def shifted (p : Point) (x : Space) : Point := pt (x+horizontal p) (p 3)

theorem shifted_eq (p : Point) (x : Space) : shifted p x=pt x 0+p := by
  funext i;refine Fin.lastCases ?_ (fun j => ?_) i
  · change p 3=0+p 3;ring
  · simp only [shifted,pt,Fin.snoc_castSucc,Pi.add_apply,horizontal]

theorem shifted_height (p : Point) (x : Space) : shifted p x 3=p 3 := pt_height ..
theorem shifted_dist (p q : Point) (x : Space) : dist (shifted p x) (shifted q x)=dist p q := by
  simp only [shifted_eq,dist_add_left]

theorem shift_bound (p : Point) (x : Space) : dist (shifted p x) p≤‖x‖ := by
  rw [shifted_eq,dist_eq_norm,add_sub_cancel_right]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i;refine Fin.lastCases ?_ (fun j => ?_) i
  · change ‖(0:ℝ)‖≤‖x‖;simp
  · simpa only [pt,Fin.snoc_castSucc] using norm_le_pi_norm x j

private theorem per {U : Point→St} (hp : PeriodicInterior 0 U) {y : ℝ} (hy : y∈band) (l : Fin 24) :
    ∀ x j, coord l (U (pt (x+Pi.single j 6) y))=coord l (U (pt x y)) := by
  have e : 2*a 0=6 := by norm_num [a]
  simpa only [e] using periodic_slice hp hy l

theorem transfer_value {U : Point→St} (hc : ContinuousOn U Slab) (hp : PeriodicInterior 0 U)
    {p : Point} (hS : p∈Slab) {B : ℝ} (hB : 0≤B)
    (h : ∀ l : Fin 24, ∃ O∈𝓝 (0:Space), ∀ᶠ T : ℕ in atTop, ∀ r∈O, ‖masked T U l (shifted p r)‖≤B) :
    ‖U p‖≤B := by
  rw [←KWXprimeU0.norm_flat]
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro l
  let f := fun x => coord l (U (pt x (p 3)))
  have hf := (coord l).continuous.comp (slice_cont U hc hS)
  have H := Input3ContinuousWindow.value_bound f hf (per hp hS l) (horizontal p) (C:=B) (by
    simpa only [shifted,readout,f] using h l)
  simp only [f,Input3InteriorSmooth.point_read] at H
  change ‖((KWXprimeU0.flat (U p) l:ℝ):ℂ)‖≤B at H
  simpa only [Complex.norm_real] using H

theorem transfer_pair {U : Point→St} (hc : ContinuousOn U Slab) (hp : PeriodicInterior 0 U)
    {p q : Point} (hS : p∈Slab) (hT : q∈Slab) {B : ℝ} (hB : 0≤B)
    (h : ∀ l : Fin 24, ∃ O∈𝓝 (0:Space), ∀ᶠ T : ℕ in atTop, ∀ r∈O,
      ‖masked T U l (shifted p r)-masked T U l (shifted q r)‖≤B) :
    ‖U p-U q‖≤B := by
  rw [←KWXprimeU0.norm_flat,map_sub]
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro l
  let f := fun x => coord l (U (pt x (p 3)))
  let g := fun x => coord l (U (pt x (q 3)))
  have H := Input3ContinuousWindow.pair_bound f g ((coord l).continuous.comp (slice_cont U hc hS))
    ((coord l).continuous.comp (slice_cont U hc hT)) (per hp hS l) (per hp hT l) (horizontal p) (horizontal q)
    (C:=B) (by simpa only [shifted,readout,f,g] using h l)
  change ‖KWXprimeU0.flat (U p) l-KWXprimeU0.flat (U q) l‖≤B
  rw [show ‖KWXprimeU0.flat (U p) l-KWXprimeU0.flat (U q) l‖=‖coord l (U p)-coord l (U q)‖ from by
    change ‖_‖=‖((KWXprimeU0.flat (U p) l:ℝ):ℂ)-((KWXprimeU0.flat (U q) l:ℝ):ℂ)‖
    rw [←Complex.ofReal_sub,Complex.norm_real]]
  simpa only [f,g,Input3InteriorSmooth.point_read] using H

end Input3MaskedJets
