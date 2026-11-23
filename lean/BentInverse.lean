import TwoStrandApproximation
import Mathlib.Topology.MetricSpace.Contracting

/-! Explicit inversion by successive approximation for the actual bent
coordinate displacement. The quantitative Lipschitz bound is an explicit
premise; this file does not derive it from ValidData or assert smoothness of
the inverse, positive Jacobian determinant, or full ValidGeometry. -/
noncomputable section
namespace KWTargetBentInverse
open KWTargetPerturbation KWTargetApproximation
open Filter Function
open scoped Topology NNReal

def displacement (d : Data) (s : Amplitude) (q : BoundaryPoint) : BoundaryPoint :=
  psi d s q-q

def inverseStep (d : Data) (s : Amplitude) (target q : BoundaryPoint) : BoundaryPoint :=
  target-displacement d s q

private theorem step_contracting (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s)) (target : BoundaryPoint) :
    ContractingWith K (inverseStep d s target) := by
  refine ⟨hK,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have he : inverseStep d s target x-inverseStep d s target y =
      -(displacement d s x-displacement d s y) := by unfold inverseStep; abel
  rw [dist_eq_norm,he,norm_neg,← dist_eq_norm]
  exact hLip.dist_le_mul x y

/-- This point is the limit of the explicit iterations certified below. -/
def psiInverse (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s)) (target : BoundaryPoint) :
    BoundaryPoint :=
  ContractingWith.fixedPoint (inverseStep d s target) (step_contracting d s K hK hLip target)

private theorem fixed_iff (d : Data) (s : Amplitude) (target q : BoundaryPoint) :
    IsFixedPt (inverseStep d s target) q ↔ psi d s q=target := by
  change target-(psi d s q-q)=q ↔ psi d s q=target
  constructor <;> intro h
  · have hh := sub_eq_iff_eq_add.mp h
    calc
      psi d s q=q+(psi d s q-q) := by abel
      _=target := hh.symm
  · rw [h]
    abel

theorem psi_inverse_right (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s)) (q : BoundaryPoint) :
    psi d s (psiInverse d s K hK hLip q)=q :=
  (fixed_iff d s q _).mp (step_contracting d s K hK hLip q).fixedPoint_isFixedPt

theorem psi_inverse_left (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s)) (q : BoundaryPoint) :
    psiInverse d s K hK hLip (psi d s q)=q := by
  exact ((step_contracting d s K hK hLip (psi d s q)).fixedPoint_unique
    ((fixed_iff d s (psi d s q) q).mpr rfl)).symm

theorem psi_inverse_eq_invFun (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s)) :
    psiInverse d s K hK hLip=Function.invFun (psi d s) := by
  have hi : Function.Injective (psi d s) :=
    Function.LeftInverse.injective (psi_inverse_left d s K hK hLip)
  exact (Function.invFun_eq_of_injective_of_rightInverse hi
    (psi_inverse_right d s K hK hLip)).symm

/-- Starting from any point, repeated q↦target-(psi(q)-q) converges to the
actual inverse; the starting point is not a hidden imported solution. -/
theorem inverse_iteration (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s))
    (target start : BoundaryPoint) :
    Tendsto (fun n : ℕ => (inverseStep d s target)^[n] start) atTop
      (𝓝 (psiInverse d s K hK hLip target)) ∧
    ∀ n : ℕ, dist ((inverseStep d s target)^[n] start) (psiInverse d s K hK hLip target) ≤
      dist start (inverseStep d s target start)*(K : ℝ)^n/(1-(K : ℝ)) :=
  ⟨(step_contracting d s K hK hLip target).tendsto_iterate_fixedPoint start,
    (step_contracting d s K hK hLip target).apriori_dist_iterate_fixedPoint_le start⟩

/-- The actual inverse is globally Lipschitz with constant (1-K)^(-1).
This yields continuity, but does not assert differentiability or smoothness. -/
theorem inverse_lipschitz (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s)) :
    LipschitzWith (⟨(1-(K : ℝ))⁻¹,
      inv_nonneg.mpr (sub_pos.mpr (show (K : ℝ)<1 from hK)).le⟩ : ℝ≥0) (psiInverse d s K hK hLip) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := (step_contracting d s K hK hLip x).fixedPoint_lipschitz_in_map
    (step_contracting d s K hK hLip y) (C := dist x y) (by
      intro z
      have he : inverseStep d s x z-inverseStep d s y z=x-y := by unfold inverseStep; abel
      rw [dist_eq_norm,he,← dist_eq_norm])
  change dist (psiInverse d s K hK hLip x) (psiInverse d s K hK hLip y) ≤ _ at hh
  simpa only [NNReal.coe_mk,div_eq_mul_inv,mul_comm] using hh

def collarInverse (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s)) (p : Point) : Point :=
  extendPoint (psiInverse d s K hK hLip (boundaryPoint p)) (p 3)

private theorem boundary_extend (q : BoundaryPoint) (y : ℝ) :
    boundaryPoint (extendPoint q y)=q := by
  funext i
  fin_cases i <;> rfl

private theorem extend_boundary (p : Point) : extendPoint (boundaryPoint p) (p 3)=p := by
  funext i
  fin_cases i <;> rfl

private theorem extend_height (q : BoundaryPoint) (y : ℝ) : extendPoint q y 3=y := rfl

theorem collar_inverse (d : Data) (s : Amplitude) (K : ℝ≥0)
    (hK : K < 1) (hLip : LipschitzWith K (displacement d s)) :
    Function.LeftInverse (collarInverse d s K hK hLip) (collarMap d s) ∧
    Function.RightInverse (collarInverse d s K hK hLip) (collarMap d s) ∧
    collarInverse d s K hK hLip=Function.invFun (collarMap d s) := by
  have hl : Function.LeftInverse (collarInverse d s K hK hLip) (collarMap d s) := by
    intro p
    simp only [collarInverse,collarMap,boundary_extend,extend_height,psi_inverse_left]
    exact extend_boundary p
  have hr : Function.RightInverse (collarInverse d s K hK hLip) (collarMap d s) := by
    intro p
    simp only [collarInverse,collarMap,boundary_extend,extend_height,psi_inverse_right]
    exact extend_boundary p
  exact ⟨hl,hr,(Function.invFun_eq_of_injective_of_rightInverse hl.injective hr).symm⟩

/-- Each height is inverted with its actual height-scaled amplitude. This
assumption is global in height, as required by the target's total map. -/
def alignmentInverse (d : Data) (s : Amplitude) (K : ℝ≥0) (hK : K < 1)
    (hLip : ∀ y : ℝ, LipschitzWith K (displacement d ((d.heightCutoff y) • s)))
    (p : Point) : Point :=
  extendPoint (psiInverse d ((d.heightCutoff (p 3)) • s) K hK (hLip (p 3))
    (boundaryPoint p)) (p 3)

theorem alignment_inverse (d : Data) (s : Amplitude) (K : ℝ≥0) (hK : K < 1)
    (hLip : ∀ y : ℝ, LipschitzWith K (displacement d ((d.heightCutoff y) • s))) :
    Function.LeftInverse (alignmentInverse d s K hK hLip) (alignment d s) ∧
    Function.RightInverse (alignmentInverse d s K hK hLip) (alignment d s) ∧
    alignmentInverse d s K hK hLip=Function.invFun (alignment d s) := by
  have hl : Function.LeftInverse (alignmentInverse d s K hK hLip) (alignment d s) := by
    intro p
    simp only [alignmentInverse,alignment,boundary_extend,extend_height,psi_inverse_left]
    exact extend_boundary p
  have hr : Function.RightInverse (alignmentInverse d s K hK hLip) (alignment d s) := by
    intro p
    simp only [alignmentInverse,alignment,boundary_extend,extend_height,psi_inverse_right]
    exact extend_boundary p
  exact ⟨hl,hr,(Function.invFun_eq_of_injective_of_rightInverse hl.injective hr).symm⟩

end KWTargetBentInverse
