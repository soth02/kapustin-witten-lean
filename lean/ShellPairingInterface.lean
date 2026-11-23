import PotentialSymmetry
import RotationShellPilot

/-! # Packet 019 frozen interface: the matrix rotation generator on fibre-valued Cartesian fields

Frozen before helper dispatch (plan `work/auto-kw-angular-review-018/NEXT-PLAN.md`, slot 3 of
`angular-017-026`).  Nothing here is proved about the hemisphere; these are the shared typed
definitions and the two finite-table sign facts every lane uses.

* `Mmat k j = (K_k K_j - K_j K_k)/2`, the frozen antisymmetric matrix table (entrywise `/2`).
* `Cmat j q = Σ_k q_k • Mmat k j`, the linear coefficient matrix of the generator.
* `fieldDeriv F q j` is the componentwise Cartesian derivative (accepted `spatialCoordDeriv`,
  slot order preserved).
* `LM F q = Σ_j formAct (Cmat j q) (fieldDeriv F q j)`, the matrix generator.
* `shellField v R q` has components `coreShell v R s q` (the literal accepted core shell).

Sign bookkeeping (PI-018): `Mmat_transpose` is the form-slot transpose sign (`Mᵀ = -M`), a
consequence of `K_skew`; `Mmat_antisymm` is the k/j antisymmetry used for the derivative IBP.
The actual adjoint of `formAct (Cmat j q)` is `formAct (Cmat j q)ᵀ = -formAct (Cmat j q)`;
the scalar IBP contributes a second minus, so the volume pairing of `LM` has a **plus** sign. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWShellAngularPairing

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- Frozen matrix `M_kj = (K_k K_j - K_j K_k) / 2` (entrywise). -/
noncomputable def Mmat (k j : Fin 3) : Fin 8 → Fin 8 → ℝ :=
  fun a b => ((∑ l : Fin 8, K k a l * K j l b) - ∑ l : Fin 8, K j a l * K k l b) / 2

/-- Linear coefficient matrix `C_j(q) = Σ_k q_k M_kj`. -/
noncomputable def Cmat (j : Fin 3) (q : SpatialPoint) : Fin 8 → Fin 8 → ℝ :=
  fun a b => ∑ k : Fin 3, q k * Mmat k j a b

/-- Componentwise Cartesian derivative of a fibre-valued field (slot order preserved). -/
noncomputable def fieldDeriv (F : SpatialPoint → ValueVec) (q : SpatialPoint) (j : Fin 3) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => spatialCoordDeriv (fun z => F z s) q j)

@[simp] theorem fieldDeriv_apply (F : SpatialPoint → ValueVec) (q : SpatialPoint) (j : Fin 3) (s : Slot) :
    fieldDeriv F q j s = spatialCoordDeriv (fun z => F z s) q j := rfl

/-- The matrix generator `L_M F (q) = Σ_j formAct (C_j q) (∂_j F q)`. -/
noncomputable def LM (F : SpatialPoint → ValueVec) (q : SpatialPoint) : ValueVec :=
  ∑ j : Fin 3, formAct (Cmat j q) (fieldDeriv F q j)

/-- The literal core-shell field: components `coreShell v R s q`. -/
noncomputable def shellField (v : SliceCorrection) (R : ℝ) (q : SpatialPoint) : ValueVec :=
  (WithLp.equiv 2 _).symm (fun s : Slot => coreShell v R s q)

@[simp] theorem shellField_apply (v : SliceCorrection) (R : ℝ) (q : SpatialPoint) (s : Slot) :
    shellField v R q s = coreShell v R s q := rfl

/-- k/j antisymmetry of the frozen table (the IBP sign source). -/
theorem Mmat_antisymm (k j : Fin 3) (a b : Fin 8) : Mmat j k a b = -(Mmat k j a b) := by
  unfold Mmat; ring

/-- Form-slot transpose sign `Mᵀ = -M`, from `K_skew` (the matrix-adjoint sign source). -/
theorem Mmat_transpose (k j : Fin 3) (a b : Fin 8) : Mmat k j b a = -(Mmat k j a b) := by
  unfold Mmat
  have h1 : ∑ l : Fin 8, K k b l * K j l a = ∑ l : Fin 8, K j a l * K k l b := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [K_skew k b l, K_skew j l a]; ring
  have h2 : ∑ l : Fin 8, K j b l * K k l a = ∑ l : Fin 8, K k a l * K j l b := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [K_skew j b l, K_skew k l a]; ring
  rw [h1, h2]; ring

theorem Cmat_transpose (j : Fin 3) (q : SpatialPoint) (a b : Fin 8) :
    Cmat j q b a = -(Cmat j q a b) := by
  unfold Cmat
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Mmat_transpose]; ring

/-- The entry table `k j ↦ Mmat k j a b` is an antisymmetric generator coefficient table. -/
theorem Mmat_entry_antisym (a b : Fin 8) : Antisym (fun k j => Mmat k j a b) :=
  fun k j => Mmat_antisymm j k a b

/-- Evaluating a finite sum of fibre vectors at a slot (PiLp sums are pointwise). -/
theorem sum_apply_slot {ι : Type} (t : Finset ι) (x : ι → ValueVec) (s : Slot) :
    (∑ i ∈ t, x i) s = ∑ i ∈ t, x i s := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Slot expansion of the generator through the accepted scalar `gen`. -/
theorem LM_apply_gen (F : SpatialPoint → ValueVec) (q : SpatialPoint) (s : Slot) :
    LM F q s = ∑ f : FormSlot,
      gen (fun k j => Mmat k j (formIdx (s.1, s.2.1)) (formIdx f)) (fun z => F z (f.1, f.2, s.2.2)) q := by
  unfold LM
  rw [sum_apply_slot]
  simp only [gen, linCoef, Cmat, formAct_apply, fieldDeriv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end KWShellAngularPairing

#print axioms KWShellAngularPairing.LM_apply_gen
#print axioms KWShellAngularPairing.Mmat_transpose
