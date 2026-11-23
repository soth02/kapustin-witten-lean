import Input3PeriodForcingRealization
import Input3AllPeriodSeparation
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545
open Input3Period
set_option autoImplicit false
noncomputable section
namespace Input3PeriodApprox

def ratio (k l : ℕ) : ℝ := a l / a k
def dilate (k l : ℕ) (p : Point) : Point := Fin.snoc (fun j : Fin 3 => ratio k l * p j.castSucc) (p 3)
theorem ratio_pos (k l : ℕ) : 0<ratio k l := div_pos (a_pos _) (a_pos _)
theorem front (k l : ℕ) (p : Point) (j : Fin 3) : dilate k l p j.castSucc = ratio k l * p j.castSucc := Fin.snoc_castSucc ..
theorem height (k l : ℕ) (p : Point) : dilate k l p 3 = p 3 := rfl
theorem reverse (k l : ℕ) (p : Point) : dilate l k (dilate k l p)=p := by
  ext i
  refine Fin.lastCases rfl (fun j => ?_) i
  rw [front,front,ratio,ratio];field_simp [(a_pos k).ne',(a_pos l).ne'];ring

theorem continuous_dilate (k l : ℕ) : Continuous (dilate k l) := by
  apply continuous_pi;intro i
  refine Fin.lastCases (continuous_apply (3:Fin 4)) (fun j => ?_) i
  simp only [front]
  exact continuous_const.mul (continuous_apply j.castSucc)

theorem cell_map (k l : ℕ) : MapsTo (dilate k l) (Q0box k) (Q0box l) := by
  intro p hp
  refine ⟨?_,hp.2⟩;intro j
  rw [front]
  have e : ratio k l*a k=a l := div_mul_cancel₀ _ (a_pos k).ne'
  rw [←e,←mul_neg]
  exact ⟨mul_lt_mul_of_pos_left (hp.1 j).1 (ratio_pos ..),mul_lt_mul_of_pos_left (hp.1 j).2 (ratio_pos ..)⟩

theorem slab_map (k l : ℕ) : MapsTo (dilate k l) Slab Slab := fun _ h => h

theorem dilate_axis (k l : ℕ) (p : Point) (j : Fin 3) :
    dilate k l (p+Pi.single j.castSucc (2*a k))=dilate k l p+Pi.single j.castSucc (2*a l) := by
  ext i
  refine Fin.lastCases ?_ (fun u => ?_) i
  · have hn : (3:Fin 4)≠j.castSucc := (Fin.castSucc_ne_last j).symm
    simp [show Fin.last 3=(3:Fin 4) from rfl,height,Pi.single_eq_of_ne hn]
  · rw [front]
    by_cases h : u=j
    · subst u;simp [front,ratio];field_simp [(a_pos k).ne'];ring
    · have hh : u.castSucc≠j.castSucc := fun e => h (Fin.castSucc_inj.mp e)
      simp [front,Pi.single_eq_of_ne hh]

theorem periodic {k l : ℕ} {U : Point → St} (h : PeriodicInterior l U) : PeriodicInterior k (U ∘ dilate k l) := by
  intro p hp j
  change U (dilate k l (p+Pi.single j.castSucc (2*a k))) = U (dilate k l p)
  rw [dilate_axis]
  exact h _ (slab_map k l hp) j

theorem dist_dilate (k l : ℕ) (p q : Point) : dist (dilate k l p) (dilate k l q) ≤ (1+ratio k l)*dist p q := by
  have r := ratio_pos k l
  apply (dist_pi_le_iff (by positivity : 0≤(1+ratio k l)*dist p q)).mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change dist (p 3) (q 3)≤_
    have hd := dist_le_pi_dist p q 3
    linarith [mul_nonneg r.le (dist_nonneg (x:=p) (y:=q))]
  · rw [front,front,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos r]
    have hd := dist_le_pi_dist p q j.castSucc
    rw [Real.dist_eq] at hd
    nlinarith only [mul_le_mul_of_nonneg_left hd r.le,dist_nonneg (x:=p) (y:=q)]

end Input3PeriodApprox
