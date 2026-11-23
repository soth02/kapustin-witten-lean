import Lin368
import First368
/-! Job 368 (c): the tie of `LSx k` to `KWL0321.PhysLm0 k` (LinProof321:40) on `DomS k`, with the exact
difference named (the seam face), plus the consumer inclusions and the (C1)/(C2) controls. -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWL368
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321

theorem Q0box_sub_Slab (k : ℕ) : Q0box k ⊆ Slab := fun _ hq => ⟨hq.2.1, hq.2.2⟩

/-- On the open chart cube the 268 realization and the 272 periodic lift agree. -/
theorem T_eq_lift (k : ℕ) (u : MState k) {q : Point} (hq : q ∈ Q0box k) : T268 k u q = lift k u q := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hq, lift, dif_pos (Q0box_y hq)]

theorem T_ev_lift (k : ℕ) (u : MState k) {q : Point} (hq : q ∈ Q0box k) : T268 k u =ᶠ[𝓝 q] lift k u :=
  Filter.eventuallyEq_of_mem ((Q0box_open k).mem_nhds hq) fun _ h => T_eq_lift k u h

/-- (C1) inclusion: the lift-differentiable submodule lies in 321's linearity domain `DomT k` (Phys321:35). -/
theorem DomS_le_DomT (k : ℕ) : DomS k ≤ DomT k := fun u hu q hq =>
  (((hu q (Q0box_sub_Slab k hq)).differentiableAt (Slab_open.mem_nhds (Q0box_sub_Slab k hq))).congr_of_eventuallyEq
    (T_ev_lift k u hq)).differentiableWithinAt

/-- **(c) tie row**: on `DomS k`, at every `m` whose chart point lies in the open chart cube,
`LSx k u m = PhysLm0 k u m`. -/
theorem LSx_eq_PhysLm0 (k : ℕ) {u : MState k} (hu : u ∈ DomS k) {m : MPt k} (hm : chart k m ∈ Q0box k) :
    LSx k u m = PhysLm0 k u m := by
  have hT : u ∈ DomT k := DomS_le_DomT k hu
  have hS : chart k m ∈ Slab := Q0box_sub_Slab k hm
  show LSx k u m = PhysLm pstdLin k u m
  rw [LSx_eq k hu, PhysLm_eq pstdLin k hT]
  unfold physS physT
  rw [if_pos hS, if_pos hm]
  have hd : DifferentiableAt ℝ (T268 k u) (chart k m) := (hT _ hm).differentiableAt ((Q0box_open k).mem_nhds hm)
  exact Pstd_local (corrOf (lift k u)) (corrOf (T268 k u)) (chart k m) (T_ev_lift k u hm).symm hd

/-- The seam face: chart points in the open slab but outside the open chart cube (tangential coordinate
`-a k`, the `Ico` endpoint). This is where `LSx` and `PhysLm0` may differ. -/
noncomputable def SeamFace (k : ℕ) : Set (MPt k) := {m | chart k m ∈ Slab ∧ chart k m ∉ Q0box k}

/-- **(c) exact difference, off the seam face**: `LSx k u m = PhysLm0 k u m` for `u ∈ DomS k`, `m ∉ SeamFace k`. -/
theorem LSx_eq_PhysLm0_off (k : ℕ) {u : MState k} (hu : u ∈ DomS k) {m : MPt k} (hm : m ∉ SeamFace k) :
    LSx k u m = PhysLm0 k u m := by
  by_cases hq : chart k m ∈ Q0box k
  · exact LSx_eq_PhysLm0 k hu hq
  · have hS : chart k m ∉ Slab := fun h => hm ⟨h, hq⟩
    show LSx k u m = PhysLm pstdLin k u m
    rw [LSx_eq k hu, PhysLm_eq pstdLin k (DomS_le_DomT k hu)]
    unfold physS physT
    rw [if_neg hS, if_neg hq]

/-- **(c) exact difference, on the seam face**: `PhysLm0` is `0` there, `LSx` is the operator of the lift. -/
theorem LSx_on_seam (k : ℕ) {u : MState k} (hu : u ∈ DomS k) {m : MPt k} (hm : m ∈ SeamFace k) :
    PhysLm0 k u m = 0 ∧ LSx k u m = Pstd (corrOf (lift k u)) (chart k m) := by
  refine ⟨?_, ?_⟩
  · show PhysLm pstdLin k u m = 0
    rw [PhysLm_eq pstdLin k (DomS_le_DomT k hu)]
    unfold physT
    rw [if_neg hm.2]
  · rw [LSx_eq k hu]
    unfold physS
    rw [if_pos hm.1]

/-- Consumer inclusions: every seam-aware carrier of 272 lies in `DomS k`. -/
theorem XlamS_le (k : ℕ) (lam : ℝ) : XlamS k lam ⊆ DomS k := fun _ h => h.1
theorem HmuGS_le (k : ℕ) (gamma mu : ℝ) : HmuGS k gamma mu ⊆ DomS k := fun _ h => h.1
theorem KsetS_le (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : KsetS k Lm lam ⊆ DomS k :=
  fun _ h => h.1.1

/-- On the seam-aware kernel carrier, `LSx` and `PhysLm0` agree off the seam face. -/
theorem KsetS_tie (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) {u : MState k} (hu : u ∈ KsetS k Lm lam)
    {m : MPt k} (hm : m ∉ SeamFace k) : LSx k u m = PhysLm0 k u m :=
  LSx_eq_PhysLm0_off k (KsetS_le k Lm lam hu) hm

/-- Consumer binder row (L-deeb7f71a3c5): `LSx k` fills the `Lm` binder of 272's `MWHypS` (stated, not proved). -/
noncomputable def MWHypS368 (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) (lam : ℝ) : Prop := MWHypS k (LSx k) Gm lam

end KWL368
