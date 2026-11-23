import Seam272
import Nonvac272
import LinProof321
/-! Job 368 (MW-L-LINEAR-Lean): MISS-L. The concrete `L` as an `ℝ`-linear map on the submodule of
lift-differentiable fields (272's `lift`, open slab `Slab`), given by the 321 eight-row operator
`KWL0321.Pstd` (Lin321:13, the unscaled `physicalLinear` at `standardReference`) applied to the periodic
lift and read at `chart k m`; extended to `MState k` by `LinearMap.exists_extend`; tied to
`KWL0321.PhysLm0 k` (LinProof321:40) off the seam face. -/
noncomputable section
open Set Filter
open scoped Classical Topology

namespace KWL368
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWL0321

/-- `lift` is additive (272's `lift`, Seam272:21). -/
theorem lift_add (k : ℕ) (u v : MState k) : lift k (u + v) = lift k u + lift k v := by
  funext p
  by_cases h : p 3 ∈ Icc (0:ℝ) 4
  · simp only [lift, dif_pos h, Pi.add_apply]
  · simp only [lift, dif_neg h, Pi.add_apply, add_zero]

theorem lift_smul (k : ℕ) (c : ℝ) (u : MState k) : lift k (c • u) = c • lift k u := by
  funext p
  by_cases h : p 3 ∈ Icc (0:ℝ) 4
  · simp only [lift, dif_pos h, Pi.smul_apply]
  · simp only [lift, dif_neg h, Pi.smul_apply, smul_zero]

theorem lift_zero (k : ℕ) : lift k (0 : MState k) = 0 := by
  funext p
  by_cases h : p 3 ∈ Icc (0:ℝ) 4
  · simp only [lift, dif_pos h, Pi.zero_apply]
  · simp only [lift, dif_neg h, Pi.zero_apply]

/-- **The lift-differentiable submodule**: torus fields whose periodic lift is differentiable on the open
slab `0 < y < 4` (the seam-aware clause of 272's `XlamS`/`HmuGS`/`KsetS`, Seam272:26,30,36). -/
noncomputable def DomS (k : ℕ) : Submodule ℝ (MState k) where
  carrier := {u | DifferentiableOn ℝ (lift k u) Slab}
  add_mem' {u v} hu hv := by
    show DifferentiableOn ℝ (lift k (u + v)) Slab; rw [lift_add]; exact hu.add hv
  zero_mem' := by
    show DifferentiableOn ℝ (lift k (0 : MState k)) Slab; rw [lift_zero]; exact differentiableOn_const 0
  smul_mem' c {u} hu := by
    show DifferentiableOn ℝ (lift k (c • u)) Slab; rw [lift_smul]; exact hu.const_smul c

/-- Pointwise slab formula: the 321 operator `Pstd` on the open slab, zero off it. -/
noncomputable def physS (f : StateField) (p : Point) : KWAlignedAugmentedSource.Value :=
  if p ∈ Slab then Pstd (corrOf f) p else 0

theorem physS_add {f g : StateField} (hf : DifferentiableOn ℝ f Slab) (hg : DifferentiableOn ℝ g Slab)
    (p : Point) : physS (f + g) p = physS f p + physS g p := by
  unfold physS
  split_ifs with hp
  · have hn := Slab_open.mem_nhds hp
    have df := (hf p hp).differentiableAt hn
    have dg := (hg p hp).differentiableAt hn
    rw [show corrOf (f + g) = corrOf f + corrOf g from rfl]
    exact Pstd_add pstdLin (corrOf f) (corrOf g) p df.fst df.snd dg.fst dg.snd
  · simp

theorem physS_smul (c : ℝ) {f : StateField} (hf : DifferentiableOn ℝ f Slab) (p : Point) :
    physS (c • f) p = c • physS f p := by
  unfold physS
  split_ifs with hp
  · have df := (hf p hp).differentiableAt (Slab_open.mem_nhds hp)
    rw [show corrOf (c • f) = c • corrOf f from rfl]
    exact Pstd_smul pstdLin c (corrOf f) p df.fst df.snd
  · simp

/-- **(a) `L` on the lift-differentiable submodule** (linearity from the accepted 321 `pstdLin`). -/
noncomputable def LS (k : ℕ) : DomS k →ₗ[ℝ] MSource k where
  toFun u m := physS (lift k (u : MState k)) (chart k m)
  map_add' u v := by
    funext m
    simp only [Submodule.coe_add, Pi.add_apply, lift_add]
    exact physS_add u.2 v.2 _
  map_smul' c u := by
    funext m
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, lift_smul]
    exact physS_smul c u.2 _

theorem LS_apply (k : ℕ) (u : DomS k) (m : MPt k) :
    LS k u m = physS (lift k (u : MState k)) (chart k m) := rfl

/-- **(b) Extension to `MState k`** by `LinearMap.exists_extend` (choice off `DomS k`). -/
noncomputable def LSx (k : ℕ) : MState k →ₗ[ℝ] MSource k :=
  Classical.choose (LinearMap.exists_extend (LS k))

theorem LSx_comp (k : ℕ) : (LSx k).comp (DomS k).subtype = LS k :=
  Classical.choose_spec (LinearMap.exists_extend (LS k))

theorem LSx_eq (k : ℕ) {u : MState k} (hu : u ∈ DomS k) (m : MPt k) :
    LSx k u m = physS (lift k u) (chart k m) :=
  congrFun (congrArg (fun F => F ⟨u, hu⟩) (LSx_comp k)) m

end KWL368
