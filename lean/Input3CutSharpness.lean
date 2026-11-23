import Input3CutEnergyControls
import Input3WeightedPhysicalPreimage
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWOneSided419 KWCut443 KWL0321
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriodRealization (raw T_raw center_in)
open Input3WeightedCriticalControl (U v)
open Input3WeightedRawDescent (Bounds normalizedSlot)
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergyControls

private def constantSlot (i : Fin 5) : St :=
  Fin.cases v (fun j => (-(Pi.single j (1:ℝ) : Point) 3) • v) i

private theorem constant_slots (i : Fin 5) {p : Point} (hp : p∈Slab) :
    normalizedSlot (-1) U i p=constantSlot i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change (p 3)^(-(-1:ℝ)) • ((p 3)⁻¹ • v)=v
    rw [neg_neg,Real.rpow_one,smul_smul,mul_inv_cancel₀ hp.1.ne',one_smul]
  · change (p 3)^(-(-1:ℝ)) • (p 3 • fderiv ℝ U p (Pi.single j 1))=-(Pi.single j (1:ℝ) : Point) 3 • v
    rw [Input3WeightedCriticalControl.slots p hp j,neg_neg,Real.rpow_one,smul_smul,smul_smul]
    congr 1
    field_simp [hp.1.ne']
    ring

private theorem critical_bounds (k : ℕ) : Bounds k (-1) U := by
  intro i
  let z := constantSlot i
  refine ⟨‖z‖,norm_nonneg _,?_,?_⟩
  · exact fun p hp => (congrArg norm (constant_slots i hp.2)).le
  · intro p hp q hq _
    rw [constant_slots i hp.2,constant_slots i hq.2,sub_self,norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _)

/-- The lower weight threshold is sharp for the exact 443 predicate itself:
the raw singular y⁻¹ mode is in the physical energy kernel and outside H⁰cut. -/
theorem below_critical (k : ℕ) {lam : ℝ} (hl : lam< -1) :
    raw k U∈KsetS1 k (PhysLm0 k) lam ∧ raw k U∉HmuS1cut k 0 ∧ ¬ CutReg k lam := by
  obtain ⟨hr,hp,_,_,he,hn⟩ := Input3WeightedCriticalControl.critical_state k
  have hw := Input3WeightedRawDescent.preimage (μ:=-1) hr hp (critical_bounds k) he
  have ker : raw k U∈KsetS1 k (PhysLm0 k) lam := by
    refine ⟨hw.2.2.2.1 lam hl,hw.2.2.2.2.trans ?_⟩
    funext m
    simp [Input3WeightedRawDescent.mask]
  have bad : raw k U∉HmuS1cut k 0 := by
    rintro ⟨_,_,C,hC,hF,_⟩
    have hv : 0<‖v‖ := norm_pos_iff.mpr (fun hz => hn (by intro p _;simp [U,hz]))
    let s := ‖v‖/(1+C+‖v‖)
    have hD : 0<1+C+‖v‖ := by linarith
    have hs : 0<s := div_pos hv hD
    have hs1 : s≤1 := (div_le_one hD).mpr (by linarith)
    have hbox := center_in k (s:=s) ⟨hs,by linarith⟩
    have hcut : pt 0 s∈Qcut k := ⟨hbox,show s≤3 by linarith⟩
    have H := hF.1 _ hcut
    simp only [neg_zero,Real.rpow_zero,one_smul,T_raw k U hbox,U,pt_height,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),←div_eq_inv_mul] at H
    have h2 := (div_le_iff₀ hs).mp H
    have heq : s*(1+C+‖v‖)=‖v‖ := div_mul_cancel₀ _ hD.ne'
    nlinarith [mul_pos hs hv]
  exact ⟨ker,bad,fun h => bad (h 0 (by linarith) zero_lt_one ker)⟩

end Input3CutEnergyControls
