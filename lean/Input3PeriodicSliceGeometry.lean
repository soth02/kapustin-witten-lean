import Input3ClosedCellHolder

open KWTargetPerturbation Set
open Input3PhysicalKernel (pt pt_height pt_slab)
open Input3OriginalProjectors (band)
open Input3FiniteChart (Space)
open KWFmu370 (St)
set_option autoImplicit false
noncomputable section
namespace Input3PeriodicHolder

noncomputable def horiz (p : Point) : Space := fun j => p j.castSucc
def Periodic (f : Space → St) := ∀ z i, f (z + Pi.single i 6) = f z
def Closed (z : Space) := ∀ j, |z j|≤3

theorem horiz_pt (z : Space) (y : ℝ) : horiz (pt z y) = z := by
  funext j; simp [horiz,pt,Fin.snoc_castSucc]

theorem pt_horiz (p : Point) : pt (horiz p) (p 3) = p := by
  funext i
  refine Fin.lastCases (pt_height _ _) (fun j => ?_) i
  simp [pt,horiz,Fin.snoc_castSucc]

theorem horiz_shift (p : Point) (i : Fin 3) (t : ℝ) :
    horiz (p + Pi.single i.castSucc t) = horiz p + Pi.single i t := by
  funext k
  simp [horiz,Pi.single_apply]

theorem pt_shift (x : Space) (y : ℝ) (i : Fin 3) (t : ℝ) :
    pt (x + Pi.single i t) y = pt x y + Pi.single i.castSucc t := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · change y = y + (Pi.single i.castSucc t : Point) 3
    rw [Pi.single_eq_of_ne (show (3:Fin 4) ≠ i.castSucc from (Fin.castSucc_ne_last i).symm),add_zero]
  · simp [pt,Fin.snoc_castSucc,Pi.single_apply]

theorem slice_periodic {U : Point → St} (hp : KWGraph545.PeriodicInterior 0 U) {s : ℝ} (hs : s∈band) :
    Periodic (fun z => U (pt z s)) := by
  intro z i
  change U (pt (z + Pi.single i 6) s) = U (pt z s)
  rw [pt_shift]
  have e := hp (pt z s) ((pt_slab z s).2 hs) i
  rw [show 2*KWMW268.a 0 = 6 by norm_num [KWMW268.a]] at e
  exact e

theorem reduce {f : Space → St} (hp : Periodic f) (z : Space) : ∃ r : Space, Closed r ∧ f r=f z := by
  have h : KWGraph545.PeriodicInterior 0 (fun p => f (horiz p)) := by
    intro p _ j
    rw [show 2*KWMW268.a 0 = 6 by norm_num [KWMW268.a]]
    change f (horiz (p+Pi.single j.castSucc 6))=_
    rw [horiz_shift,hp]
  obtain ⟨r,_,hr,he⟩ := KWFprimeBoxSlab265.reduce_closed h ((pt_slab z 1).2 (by constructor <;> norm_num))
  exact ⟨horiz r,fun j => abs_le.mpr (hr j),by simpa only [horiz_pt] using he⟩

theorem arc {f : ℝ → St} {d E : ℝ} (hp : Function.Periodic f 6) (hE : 0≤E) (hd : d≤2)
    (hb : ∀ u ∈ Icc (-3:ℝ) 3, ∀ v ∈ Icc (-3:ℝ) 3, |u-v|≤d → ‖f u-f v‖≤E)
    {u v : ℝ} (hu : u ∈ Icc (-3:ℝ) 3) (huv : |u-v|≤d) : ‖f u-f v‖ ≤ 2*E := by
  obtain ⟨h1,h2⟩ := abs_le.mp huv
  by_cases lo : v < -3
  · have hr : v+6 ∈ Icc (-3:ℝ) 3 := ⟨by linarith [hu.1],by linarith⟩
    have hL := hb u hu (-3) (by constructor <;> norm_num) (abs_le.mpr ⟨by linarith [hu.1],by linarith⟩)
    have hR := hb 3 (by constructor <;> norm_num) (v+6) hr (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.1]⟩)
    rw [hp v,show f 3=f (-3) by convert hp (-3) using 1; norm_num] at hR
    simpa only [two_mul] using (norm_sub_le_norm_sub_add_norm_sub (f u) (f (-3)) (f v)).trans (add_le_add hL hR)
  by_cases hi : 3<v
  · have hr : v-6 ∈ Icc (-3:ℝ) 3 := ⟨by linarith,by linarith [hu.2]⟩
    have hL := hb u hu 3 (by constructor <;> norm_num) (abs_le.mpr ⟨by linarith,by linarith [hu.2]⟩)
    have hR := hb (-3) (by constructor <;> norm_num) (v-6) hr (abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.2]⟩)
    rw [show f (v-6)=f v by simpa using (hp (v-6)).symm,← show f 3=f (-3) by convert hp (-3) using 1; norm_num] at hR
    simpa only [two_mul] using (norm_sub_le_norm_sub_add_norm_sub (f u) (f 3) (f v)).trans (add_le_add hL hR)
  exact (hb u hu v ⟨le_of_not_gt lo,le_of_not_gt hi⟩ huv).trans (by linarith)

end Input3PeriodicHolder
