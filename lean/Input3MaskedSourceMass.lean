import Input3MaskedGreenCell
import Input3FiniteMaskBounds
import Input3RemoteGeometricSeparation
open Set Filter MeasureTheory CubeOrthogonality1160 Input3AllPeriodSeparation
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel
open Input3MaskedGreen (rowSymbol symbolMatrix packed packMap physical truncated)
open Input3PhysicalKernel (disp)
open Input3ForcedFlux (forcingModes)
open Input3AllPeriod (branch horizontal)
open Input3ContinuousWindow (box window)
open scoped Matrix Interval Topology
set_option autoImplicit false
noncomputable section
namespace Input3SeparatedSource

def packCost : ℝ := ∑ j : Fin 24, ‖packMap j‖

theorem packCost_nonneg : 0≤packCost := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

def sourceMass (G : Point→St) : ℝ := ∫ z in truncated 3, ‖G z‖

theorem sourceMass_nonneg (G : Point→St) : 0≤sourceMass G := integral_nonneg (fun _ => norm_nonneg _)

theorem row_estimate {M : M24} (v : St) (i : Fin 24) {K : ℝ} (hK : 0≤K)
    (h : ∀ j, ‖M i j‖≤K) : ‖M.mulVec (packed v) i‖≤(K*packCost)*‖v‖ := by
  change ‖∑ j : Fin 24, M i j*packed v j‖≤_
  apply (norm_sum_le _ _).trans
  unfold packCost
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,←Input3MaskedGreen.packMap_apply, mul_assoc]
  exact mul_le_mul (h j) ((packMap j).le_opNorm v) (norm_nonneg _) hK

abbrev modes := Input3LocalGreen.GreenReadout

theorem read_row (S : Finset Label) (m : Label→ℂ) {V G : Point→St} (hc : ContinuousOn G Slab)
    (hi : IntegrableOn G (Q0box 0)) (hm : modes V G) {q : Point} (hq : q∈Slab) (hy : q 3≤3)
    (i : Fin 5) (l : Fin 24) :
    Input3MaskedJets.row S m V l i q =
    ∫ z in truncated 3, (symbolMatrix S m (coeff i (q 3) (z 3)) (disp q z)).mulVec (packed (G z)) l := by
  have H := (Input3MaskedGreen.left_physical S m (rowSymbol i (q 3)) V G hc hi hq.1 hy (by norm_num)
    (hm _ hq.1 hy) (horizontal q) l).2
  simp only [Input3MaskedJets.row,Input3MaskedJets.phi]
  simp only [physical,Input3MaskedGreen.row_product] at H
  exact H

theorem integrate_row (S : Finset Label) (m : Label→ℂ) {V G : Point→St} (hc : ContinuousOn G Slab)
    (hi : IntegrableOn G (Q0box 0)) (hm : modes V G) {q : Point} (hq : q∈Slab) (hy : q 3≤3)
    (i : Fin 5) (l : Fin 24) {K : ℝ} (hK : 0≤K)
    (hb : ∀ z∈truncated 3, G z≠0 → ∀ j, ‖symbolMatrix S m (coeff i (q 3) (z 3)) (disp q z) l j‖≤K*q 3) :
    ‖Input3MaskedJets.row S m V l i q‖≤(K*packCost*sourceMass G)*q 3 := by
  rw [read_row S m hc hi hm hq hy]
  let A := (K*q 3)*packCost
  have hI : IntegrableOn G (truncated 3) := hi.mono_set inter_subset_left
  apply (norm_integral_le_of_norm_le (hI.norm.const_mul A) ?_).trans_eq
  · rw [integral_const_mul]
    change (K*q 3*packCost)*sourceMass G=(K*packCost*sourceMass G)*q 3
    ring
  · filter_upwards [ae_restrict_mem (μ:=volume) ((KWMW268Seam.Q0box_open 0).measurableSet.inter
      (measurableSet_lt (measurable_pi_apply _) measurable_const))] with z hz
    by_cases e : G z=0
    · have z0 : packed (G z)=0 := by rw [e];funext j;rw [←Input3MaskedGreen.packMap_apply,map_zero];rfl
      rw [z0,Matrix.mulVec_zero,Pi.zero_apply,norm_zero,e,norm_zero,mul_zero]
    · exact row_estimate (G z) l (mul_nonneg hK hq.1.le) (hb z hz e)

end Input3SeparatedSource
