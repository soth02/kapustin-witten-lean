import Input3CutFloorValues
import Input3HomogeneousWeightedSlots
import HordLocalizedMWSource857
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriodSeparation (Space)
open HordLocalizedMWSource857
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergy

def cut (U : Point→St) (p : Point) := HordRouteAPostU4a814.chi463 (p 3-9/8) • U p
def dil (k : ℕ) := (Input3WeightedDilation.scale k)⁻¹
def base (k : ℕ) (U : Point→St) (p : Point) := cut U (dil k • p)

theorem dil_pos (k : ℕ) : 0<dil k := inv_pos.mpr (Input3WeightedDilation.scale_pos k)
theorem undil (k : ℕ) (p : Point) : dil k • (Input3WeightedDilation.scale k • p)=p :=
  inv_smul_smul₀ (Input3WeightedDilation.scale_pos k).ne' p

theorem cut_one (U : Point→St) {p : Point} (hp : p 3≤25/8) : cut U p=U p := by
  rw [cut,chi463_eq_one_of_le (by linarith : p 3 - 9/8 ≤ 2),one_smul]

theorem cut_zero (U : Point→St) {p : Point} (hp : 29/8≤p 3) : cut U p=0 := by
  rw [cut,chi463_eq_zero_of_ge (by linarith : 5/2 ≤ p 3 - 9/8),zero_smul]

theorem cut_smooth {U : Point→St} (hU : ContDiffOn ℝ ∞ U Slab) {p : Point} (hp : 0<p 3) :
    ContDiffAt ℝ ∞ (cut U) p := by
  by_cases h : p 3<4
  · have hd := hU.contDiffAt (Slab_open.mem_nhds (show p∈Slab from ⟨hp,h⟩))
    exact (contDiff_chi463.comp ((contDiff_apply ℝ ℝ (3:Fin 4)).sub contDiff_const)).contDiffAt.smul hd
  · apply (contDiffAt_const (c:=(0:St))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const (continuous_apply (3:Fin 4))).mem_nhds
      (show p∈{z : Point | 29/8<z 3} by change 29/8<p 3; linarith)] with z hz
    exact cut_zero U hz.le

theorem cut_periodic {k : ℕ} {U : Point→St} (hu : PeriodicInterior k U) {p : Point} (hp : 0<p 3)
    (j : Fin 3) : cut U (p+Pi.single j.castSucc (2*a k))=cut U p := by
  have ht : (p+(Pi.single j.castSucc (2*a k):Point)) 3=p 3 := by
    have he : (Pi.single j.castSucc (2*a k) : Point) 3=0 := Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm _
    exact add_eq_left.mpr he
  by_cases h : p 3<4
  · unfold cut
    rw [ht]
    exact congrArg (_ • ·) (hu p ⟨hp,h⟩ j)
  · rw [cut_zero U (by rw [ht];linarith),cut_zero U (by linarith)]

theorem base_smooth {k : ℕ} {U : Point→St} (hU : ContDiffOn ℝ ∞ U Slab) {p : Point} (hp : 0<p 3) :
    ContDiffAt ℝ ∞ (base k U) p :=
  (cut_smooth hU (p:=dil k • p) (mul_pos (dil_pos k) hp)).comp p (contDiff_const.smul contDiff_id).contDiffAt

private theorem dil_axis (k : ℕ) (j : Fin 3) (p : Point) :
    dil k • (p+Pi.single j.castSucc (2*a 0))=dil k • p+Pi.single j.castSucc (2*a k) := by
  let v : Point := dil k • p+Pi.single j.castSucc (2*a k)
  have h : Input3WeightedDilation.scale k • v=p+Pi.single j.castSucc (2*a 0) :=
    (Input3WeightedDilation.scale_axis k j (dil k • p)).trans (congrArg
      (fun z : Point => z+Pi.single j.castSucc (2*a 0)) (smul_inv_smul₀ (Input3WeightedDilation.scale_pos k).ne' p))
  exact (congrArg (fun z : Point => dil k • z) h.symm).trans (undil k v)

theorem base_periodic {k : ℕ} {U : Point→St} (hU : PeriodicInterior k U) : PeriodicInterior 0 (base k U) := by
  intro p hp j
  exact (congrArg (cut U) (dil_axis k j p)).trans
    (cut_periodic hU (p:=dil k • p) (show 0<(dil k • p : Point) 3 from mul_pos (dil_pos k) hp.1) j)

theorem base_zero {k : ℕ} (U : Point→St) {p : Point} (hp : 29/8≤p 3) : base k U p=0 := by
  apply cut_zero
  change 29/8≤dil k*p 3
  have hd : 1≤dil k := (one_le_inv₀ (Input3WeightedDilation.scale_pos k)).mpr (Input3WeightedDilation.scale_le_one k)
  nlinarith [mul_le_mul_of_nonneg_right hd (by linarith : 0≤p 3)]

theorem base_trace (k : ℕ) (U : Point→St) : KWXprimeU1.TraceBC (base k U) := by
  intro x
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)]
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (29/8:ℝ)<4 by norm_num)] with y hy
  rw [base_zero U (by rw [KWXprimeU1.atHeight_y];exact hy.1.le),map_zero]
  
theorem base_low_operator {k : ℕ} {U : Point→St} (hU : ContDiffOn ℝ ∞ U Slab)
    (he : EqOn (lphysSlab U) 0 Slab) {p : Point} (hp : 0<p 3) (ht : dil k*p 3 < 1) :
    lphysSlab (base k U) p=0 := by
  have hs : dil k • p∈Slab := ⟨mul_pos (dil_pos k) hp,by change dil k*p 3<4;linarith⟩
  have hd := (hU.contDiffAt (Slab_open.mem_nhds hs)).differentiableAt (by simp)
  have eg : base k U =ᶠ[𝓝 p] fun q => U (dil k • q) := by
    filter_upwards [(isOpen_lt (continuous_const.mul (continuous_apply (3:Fin 4))) continuous_const).mem_nhds
      (show p∈{z : Point | dil k*z 3<1} from ht)] with z hz
    exact cut_one U (by change dil k*z 3≤25/8; change dil k*z 3<1 at hz;linarith)
  have eq : lphysSlab (base k U) p=lphysSlab (fun q => U (dil k • q)) p := by
    rw [lphysSlab,lphysSlab,eg.fderiv_eq,eg.self_of_nhds]
  rw [eq,Input3WeightedDilation.physical_homothety (dil_pos k) hp hd,he hs,Pi.zero_apply,smul_zero]

end Input3CutEnergy
