/-
Packet 037, lane B: coefficient reassembly for the singular cross-term seam.

Two pointwise, analysis-free facts feeding the parent's `hassemble`:

* `dkappa_affine` — the differentiated slot matrix `⟪e_s, K_j (dM j n e_t)⟫` is exactly the
  accepted tangential derivative `Dcc` of the affine weight of `KWSingular036B.kappa_affine`,
  with the SAME constant coefficients `kap0, kap1`.
* `assemble_algebra` — the pure real recombination of the seam terms, valid on the whole
  sphere, including the equator `h = 0` (where Lean's division by zero makes both sides `0`).
-/
import ContractionPremises036

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSlot037B

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The differentiated slot matrix is `Dcc` of the accepted affine weight -/

/-- **Differentiated affineness of the slot matrix.**  The `dM` analogue of
`KWSingular036B.kappa_affine`: the tangential derivative of the slot matrix is the accepted
`Dcc` of its affine weight, with the same constant coefficients. -/
theorem dkappa_affine (j : Fin 3) (s t : Slot) (u : sphere (0 : E3) 1) :
    ⟪KWSingular036B.eSlot s,
        formAct (K j) (KWSingular035.dM j ((u : E3)) (KWSingular036B.eSlot t))⟫_ℝ
      = KWSingular035A2.Dcc (KWSingular036B.kapC j s t) (KWSingular036B.kap0 j s t)
          (KWSingular036B.kap1 j s t) j u := by
  have flip : ∀ i : Fin 3,
      (if j = i then (1 : ℝ) else 0) = (if i = j then (1 : ℝ) else 0) := by
    intro i
    rcases eq_or_ne j i with h | h
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [KWSingular035.dM]
  rw [KWPotentialSymmetry.formAct_add, KWPotentialSymmetry.formAct_smul,
    KWPotentialSymmetry.formAct_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  rw [flip 0, flip 1]
  simp only [KWSingular035A2.Dcc, KWSingular036B.kap0, KWSingular036B.kap1]
  ring

/-! ## 2. The scalar recombination at the seam -/

/-- **The seam recombination.**  Pure real arithmetic, stated for every height `h`, including
`h = 0`, where Lean's `x / 0 = 0` makes both sides literally `0`.  No `h ≠ 0` hypothesis. -/
theorem assemble_algebra (h : ℝ) (nn KM KdM : Fin 3 → ℝ) (hn2 : nn 2 = h) :
    (∑ j : Fin 3, -((KM j * (if (2 : Fin 3) = j then (1:ℝ) else 0) / h ^ 2
        + (nn j * KM j - KdM j) / h)))
      = ((∑ j : Fin 3, KdM j) - 2 * (∑ j : Fin 3, nn j * KM j)) / h
        - (KM 2 - h * (∑ j : Fin 3, nn j * KM j)) / h ^ 2 := by
  have e0 : (if (2 : Fin 3) = (0 : Fin 3) then (1:ℝ) else 0) = 0 :=
    if_neg (show ¬((2 : Fin 3) = (0 : Fin 3)) by decide)
  have e1 : (if (2 : Fin 3) = (1 : Fin 3) then (1:ℝ) else 0) = 0 :=
    if_neg (show ¬((2 : Fin 3) = (1 : Fin 3)) by decide)
  have e2 : (if (2 : Fin 3) = (2 : Fin 3) then (1:ℝ) else 0) = 1 :=
    if_pos (rfl : (2 : Fin 3) = (2 : Fin 3))
  simp only [Fin.sum_univ_three, e0, e1, e2]
  rcases eq_or_ne h 0 with h0 | h0
  · subst h0
    simp
  · field_simp
    ring

end KWSlot037B

#print axioms KWSlot037B.dkappa_affine
#print axioms KWSlot037B.assemble_algebra
