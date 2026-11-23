import Input3ClosedChart
import Input3WrappedBridge

open Set KWTargetPerturbation Input3PhysicalKernel KWFprime255
set_option autoImplicit false
noncomputable section
namespace Input3Shell

theorem radius_coords (p q : Point) :
    (∀ j : Fin 3, |wrap (p j.castSucc-q j.castSucc)| ≤ rT p q) ∧ |p 3-q 3| ≤ rT p q := by
  let a := fun j : Fin 3 => |wrap (p j.castSucc - q j.castSucc)| ^ 2
  have ha (j : Fin 3) : 0 ≤ a j := sq_nonneg _
  have ht : 0 ≤ ∑ j, a j := Finset.sum_nonneg (fun j _ => ha j)
  have hy := sq_nonneg (p 3-q 3)
  constructor
  · intro j
    have h := Finset.single_le_sum (f:=a) (fun j _ => ha j) (Finset.mem_univ j)
    exact (Real.le_sqrt (abs_nonneg _) (add_nonneg ht hy)).mpr (h.trans (le_add_of_nonneg_right hy))
  · apply (Real.le_sqrt (abs_nonneg _) (add_nonneg ht hy)).mpr
    rw [sq_abs]
    linarith

/-- The literal chart bound extends across any combination of cell faces,
at the same starting height, with a uniform constant two. -/
theorem torus_increment {H : Point → KWFmu370.St} (hc : ContinuousOn H KWMW272.Slab)
    (hP : KWGraph545.PeriodicInterior 0 H) {N : ℝ} (hN : 0 ≤ N) (hR : RhoBound N H)
    {p q : Point} (hp : ClosedCell p) (hq : ClosedCell q) (hd : rT p q ≤ p 3/2) :
    ‖H p - H q‖ ≤ 2*N*(rT p q/p 3)^(1/3:ℝ) := by
  choose c d k c_in d_in hk hc' hd' using
    (fun j : Fin 3 => circle_bridge (p j.castSucc) (q j.castSucc) (hp.1 j) (hq.1 j))
  let a := pt c (p 3)
  let b := pt d (p 3)
  have ha3 : a 3 = p 3 := pt_height .. 
  have hb3 : b 3 = p 3 := pt_height ..
  have ha : ClosedCell a := ⟨fun j => by simpa only [a,pt,Fin.snoc_castSucc] using c_in j,ha3.symm ▸ hp.2⟩
  have hb : ClosedCell b := ⟨fun j => by simpa only [b,pt,Fin.snoc_castSucc] using d_in j,hb3.symm ▸ hp.2⟩
  have hab : H a = H b := by
    dsimp only [a,b]
    rw [show c = fun j => d j+(k j:ℝ)*6 from funext hk]
    exact period_lattice hP d hp.2 k
  have ⟨hgeo,hy⟩ := radius_coords p q
  have hz : 0 ≤ rT p q := (abs_nonneg _).trans hy
  have hpa : dist p a ≤ rT p q := by
    apply (dist_pi_le_iff hz).mpr
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change dist (p 3) (a 3) ≤ _
      simpa only [ha3,dist_self] using hz
    · rw [Real.dist_eq]
      simpa only [a,pt,Fin.snoc_castSucc] using (hc' j).trans (hgeo j)
  have hbq : dist b q ≤ rT p q := by
    apply (dist_pi_le_iff hz).mpr
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change dist (b 3) (q 3) ≤ _
      simpa only [hb3,Real.dist_eq] using hy
    · rw [Real.dist_eq]
      simpa only [b,pt,Fin.snoc_castSucc] using (hd' j).trans (hgeo j)
  have e1 := closed_increment hc hN hR hp ha _ hpa hd
  have e2 := closed_increment hc hN hR hb hq _ hbq (hb3.symm ▸ hd)
  rw [hb3] at e2
  have tri := norm_sub_le_norm_sub_add_norm_sub (H p) (H a) (H q)
  rw [hab] at e1 tri
  linarith

end Input3Shell
