import Input3PeriodDilation
import Input3PeriodPhysicalClass
import Input3PeriodSlotBounds
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545 Input3Period Input3PeriodApprox
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open KWXprimeU1 (RhoD)
open Input3FiniteForcing (fieldSlots)
set_option autoImplicit false
noncomputable section
namespace Input3WeightedDilation

def scale (k : ℕ) := ratio k 0

theorem scale_pos (k : ℕ) : 0<scale k := ratio_pos ..
theorem scale_le_one (k : ℕ) : scale k≤1 := (div_le_one (a_pos k)).mpr (by simp [a])
theorem scale_period (k : ℕ) : scale k*(2*a k)=2*a 0 := by
  unfold scale ratio;field_simp [(a_pos k).ne'];ring
theorem scale_dist {t : ℝ} (ht : 0≤t) (p q : Point) : dist (t • p) (t • q)=t*dist p q := by
  simp only [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
theorem scale_height (t : ℝ) (p : Point) : (t • p) 3=t*p 3 := rfl
theorem scale_slab (k : ℕ) : MapsTo (fun p : Point => scale k • p) Slab Slab := by
  intro p hp
  exact ⟨mul_pos (scale_pos k) hp.1,((mul_le_mul_of_nonneg_right (scale_le_one k) hp.1.le).trans_lt (by simpa using hp.2))⟩
theorem scale_cell (k : ℕ) : MapsTo (fun p : Point => scale k • p) (Q0box k) (Q0box 0) := by
  intro p hp
  refine ⟨fun j => ?_,scale_slab k hp.2⟩
  simpa only [front] using (cell_map k 0 hp).1 j
theorem scale_axis (k : ℕ) (j : Fin 3) (p : Point) :
    scale k • (p+Pi.single j.castSucc (2*a k))=scale k • p+Pi.single j.castSucc (2*a 0) := by
  rw [smul_add];congr 1
  ext i
  by_cases h : i=j.castSucc
  · subst i;simp [scale_period,Pi.smul_apply,smul_eq_mul]
  · simp [Pi.single_eq_of_ne h,Pi.smul_apply]
theorem scale_periodic (k : ℕ) {U : Point→St} (h : PeriodicInterior 0 U) :
    PeriodicInterior k (fun p => U (scale k • p)) := by
  intro p hp i
  change U (scale k • (p+Pi.single i.castSucc (2*a k)))=_
  rw [scale_axis]
  exact h _ (scale_slab k hp) i

theorem rho_scaled {k : ℕ} {U : Point→St} {C : ℝ} (h : RhoBound 0 C U) :
    RhoBound k C (fun p => U (scale k • p)) := by
  refine ⟨fun p hp => h.1 _ (scale_cell k hp),?_⟩
  intro p hp q hq hd
  have ht := scale_pos k
  have H := h.2 _ (scale_cell k hp) _ (scale_cell k hq)
    (by change dist (scale k • p) (scale k • q)≤(scale k*p 3)/2;rw [scale_dist ht.le];nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hd)])
  simpa only [scale_dist ht.le,scale_height,mul_div_mul_left _ _ ht.ne'] using H

theorem slot_homothety {t : ℝ} {p : Point} {U : Point→St} (h : DifferentiableAt ℝ U (t • p)) (i : Fin 5) :
    fieldSlots (fun q => U (t • q)) i p=fieldSlots U i (t • p) := by
  refine Fin.cases rfl (fun j => ?_) i
  have hd := h.hasFDerivAt.comp p ((hasFDerivAt_id p).const_smul t)
  have e := congrArg (fun D : Point →L[ℝ] St => D (Pi.single j 1)) hd.fderiv
  change fderiv ℝ (fun q : Point => U (t • q)) p (Pi.single j 1)=fderiv ℝ U (t • p) (t • (Pi.single j 1 : Point)) at e
  change p 3 • fderiv ℝ (fun q : Point => U (t • q)) p _=(t*p 3) • fderiv ℝ U (t • p) _
  rw [e,map_smul,smul_smul,mul_comm]

/-- Isotropic scaling commutes with the actual height-weighted operator,
including the regular singular zeroth-order term. -/
theorem physical_homothety {t : ℝ} (ht : 0<t) {p : Point} (hy : 0<p 3) {U : Point→St}
    (h : DifferentiableAt ℝ U (t • p)) :
    lphysSlab (fun q => U (t • q)) p=t • lphysSlab U (t • p) := by
  have e : weightedPhysical (fun q => U (t • q)) p=weightedPhysical U (t • p) := by
    unfold weightedPhysical
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg _ (slot_homothety h i.succ)
  rw [←weighted_equation _ hy.ne',←weighted_equation _ (mul_pos ht hy).ne',scale_height,
    ←smul_smul,smul_comm t] at e
  exact (smul_right_injective _ hy.ne') e

end Input3WeightedDilation
