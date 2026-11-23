import Input3AllPeriodWeightedNearSolution
import Input3LocalEnergyRepresentation
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWGraph545
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriodSeparation (Space Label profile)
open Input3OriginalProjectors (band)
open Input3ForcedFlux (forcingModes)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3LocalGreen

def mag (k : ℕ) := a k/3
theorem mag_pos (k : ℕ) : 0<mag k := div_pos (a_pos k) (by norm_num)
theorem mag_ge_one (k : ℕ) : 1≤mag k := by simp only [mag,a];linarith [Nat.cast_nonneg (α:=ℝ) k]
theorem mag_period (k : ℕ) : mag k*(2*a 0)=2*a k := by norm_num [mag,a];ring

def trim (U : Point→St) (p : Point) := if p 3<3 then U p else 0
def compress (k : ℕ) (U : Point→St) (p : Point) := trim U (mag k • p)

theorem trim_low (U : Point→St) {p : Point} (h : p 3<3) : trim U =ᶠ[𝓝 p] U := by
  filter_upwards [(isOpen_lt (continuous_apply (3:Fin 4)) continuous_const).mem_nhds h] with q hq
  exact if_pos hq

theorem trim_high {U : Point→St} (hz : ∀ p∈Slab, 2≤p 3 → U p=0) {p : Point} (h : 2≤p 3) :
    trim U p=0 := by
  unfold trim; split
  next hx => exact hz p ⟨by linarith,by linarith⟩ h
  next => rfl

theorem trim_zero_near {U : Point→St} (hz : ∀ p∈Slab, 2≤p 3 → U p=0) {p : Point} (h : 2<p 3) :
    trim U =ᶠ[𝓝 p] 0 := by
  filter_upwards [(isOpen_lt continuous_const (continuous_apply (3:Fin 4))).mem_nhds h] with q hq
  exact trim_high hz hq.le

theorem trim_diff {U : Point→St} (hD : DifferentiableOn ℝ U Slab) (hz : ∀ p∈Slab, 2≤p 3 → U p=0)
    {p : Point} (h : 0<p 3) : DifferentiableAt ℝ (trim U) p := by
  by_cases h3 : p 3<3
  · exact ((hD p ⟨h,by linarith⟩).differentiableAt (Slab_open.mem_nhds ⟨h,by linarith⟩)).congr_of_eventuallyEq (trim_low U h3)
  · exact (differentiableAt_const (c:=(0:St))).congr_of_eventuallyEq (trim_zero_near hz (by linarith))

theorem trim_cont {F : Point→St} (hc : ContinuousOn F Slab) (hz : ∀ p∈Slab, 2≤p 3 → F p=0)
    {p : Point} (h : 0<p 3) : ContinuousAt (trim F) p := by
  by_cases h3 : p 3<3
  · exact ((hc p ⟨h,by linarith⟩).continuousAt (Slab_open.mem_nhds ⟨h,by linarith⟩)).congr (trim_low F h3).symm
  · exact (continuousAt_const (y:=(0:St))).congr (trim_zero_near hz (by linarith)).symm

theorem compress_diff {k : ℕ} {U : Point→St} (hD : DifferentiableOn ℝ U Slab)
    (hz : ∀ p∈Slab, 2≤p 3 → U p=0) : DifferentiableOn ℝ (compress k U) Slab :=
  fun p hp => ((trim_diff hD hz (p:=mag k • p) (mul_pos (mag_pos k) hp.1)).comp p
    (differentiableAt_id.const_smul _)).differentiableWithinAt

theorem compress_cont {k : ℕ} {F : Point→St} (hc : ContinuousOn F Slab)
    (hz : ∀ p∈Slab, 2≤p 3 → F p=0) : ContinuousOn (compress k F) Slab :=
  fun p hp => ((trim_cont hc hz (p:=mag k • p) (mul_pos (mag_pos k) hp.1)).comp
    (continuousAt_id.const_smul _)).continuousWithinAt

theorem compress_per {k : ℕ} {U : Point→St} (hp : PeriodicInterior k U) : PeriodicInterior 0 (compress k U) := by
  intro p hS j
  have hs : mag k • (Pi.single j.castSucc (2*a 0):Point)=Pi.single j.castSucc (2*a k) := by
    ext i;by_cases h : i=j.castSucc
    · subst i;simp only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mag_period]
    · simp only [Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero]
  change trim U (mag k • (p+_))=trim U (mag k • p)
  rw [smul_add,hs]
  have h3 : (3:Fin 4)≠j.castSucc := (Fin.castSucc_lt_last j).ne'
  unfold trim
  simp only [Pi.add_apply,Pi.single_eq_of_ne h3,add_zero]
  split
  next ht => exact hp _ ⟨mul_pos (mag_pos k) hS.1,by linarith⟩ j
  next => rfl

theorem mag_cell {k : ℕ} {p : Point} (hp : p∈Q0box 0) (h : mag k*p 3<4) : mag k • p∈Q0box k := by
  have e : mag k*a 0=a k := by norm_num [mag,a]
  refine ⟨fun j => ?_,mul_pos (mag_pos k) hp.2.1,h⟩
  have h1 := mul_lt_mul_of_pos_left (hp.1 j).1 (mag_pos k)
  have h2 := mul_lt_mul_of_pos_left (hp.1 j).2 (mag_pos k)
  simpa only [Pi.smul_apply,smul_eq_mul,mul_neg,e] using And.intro h1 h2

theorem compress_equation {k : ℕ} {U F : Point→St} (hD : DifferentiableOn ℝ U Slab)
    (hU : ∀ p∈Slab, 2≤p 3 → U p=0) (hE : EqOn (lphysSlab U) F (Q0box k)) :
    EqOn (lphysSlab (compress k U)) (fun p => mag k • compress k F p) (Q0box 0) := by
  intro p hp
  let q := mag k • p
  have h := Input3WeightedDilation.physical_homothety (mag_pos k) hp.2.1
    (trim_diff hD hU (p:=q) (mul_pos (mag_pos k) hp.2.1))
  change lphysSlab (fun z => trim U (mag k • z)) p=mag k • trim F q
  rw [h]
  by_cases h3 : q 3<3
  · have eq := trim_low U h3
    have hq := mag_cell hp (show mag k*p 3<4 from lt_trans h3 (by norm_num))
    have e : lphysSlab (trim U) q=lphysSlab U q := by simp only [lphysSlab,eq.fderiv_eq,eq.eq_of_nhds]
    exact congrArg (fun v : St => mag k • v) (e.trans ((hE hq).trans (if_pos h3).symm))
  · have eq := trim_zero_near hU (show 2<q 3 by linarith)
    have e : lphysSlab (trim U) q=0 := by
      simp only [lphysSlab,eq.fderiv_eq,eq.eq_of_nhds,show (0:Point→St)=(fun _ => 0) from rfl,
        fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,map_zero,Finset.sum_const_zero,smul_zero,add_zero]
    rw [show trim F q=0 from if_neg h3,e]

end Input3LocalGreen
