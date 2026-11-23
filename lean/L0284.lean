import Nonvac272
/-! Job 284: concrete model operator `L0 k : MState k →ₗ[ℝ] MSource k` (the `Lm` binder type of `D268`).
Formula (264 (a): `V₀ = span{r ∂_y, r ∂_{x_i}}`): on fields whose periodic lift is differentiable on the open
slab, `L0 u (m) = Σ_axis σ axis (r · ∂_axis (lift u)) + c (lift u)` evaluated at `chart k m` (zero off the slab);
`σ`, `c` are the symbol/zeroth-order coefficient maps `State →ₗ Value`. `fderiv` is not linear off the
differentiable subspace, so `L0` is the (choice) linear extension of the formula from the submodule `Dsub k`
(which contains `XlamS k λ`); on `Dsub k` it equals the formula (`L0_eq`). -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWL0284
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

abbrev St := KWA1BackgroundInteraction.State
abbrev Val := KWAlignedAugmentedSource.Value

theorem lift_add (k : ℕ) (u v : MState k) : lift k (u + v) = lift k u + lift k v := by
  funext p; simp only [lift, Pi.add_apply]; split_ifs <;> simp

theorem lift_smul (k : ℕ) (c : ℝ) (u : MState k) : lift k (c • u) = c • lift k u := by
  funext p; simp only [lift, Pi.smul_apply]; split_ifs <;> simp

theorem lift_zero (k : ℕ) : lift k (0 : MState k) = 0 := by
  funext p; simp only [lift, Pi.zero_apply]; split_ifs <;> rfl

/-- Fields whose periodic lift is differentiable on the open slab (seam included). -/
noncomputable def Dsub (k : ℕ) : Submodule ℝ (MState k) where
  carrier := {u | DifferentiableOn ℝ (lift k u) Slab}
  add_mem' {u v} hu hv := by show DifferentiableOn ℝ (lift k (u + v)) Slab; rw [lift_add]; exact hu.add hv
  zero_mem' := by show DifferentiableOn ℝ (lift k 0) Slab; rw [lift_zero]; exact differentiableOn_const 0
  smul_mem' c {u} hu := by show DifferentiableOn ℝ (lift k (c • u)) Slab; rw [lift_smul]; exact hu.const_smul c

theorem XlamS_Dsub (k : ℕ) (lam : ℝ) : XlamS k lam ⊆ Dsub k := fun _ h => h.1

/-- Pointwise formula at a point of `Point` with scaling weight `w` (the model uses `w = rS`). -/
def formAt (w : ℝ → ℝ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (f : Point → St) (p : Point) : Val :=
  if p ∈ Slab then (∑ axis : Fin 4, σ axis (w (p 3) • fderiv ℝ f p (Pi.single axis 1))) + c (f p) else 0

theorem formAt_add (w : ℝ → ℝ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) {f g : Point → St}
    (hf : DifferentiableOn ℝ f Slab) (hg : DifferentiableOn ℝ g Slab) (p : Point) :
    formAt w σ c (f + g) p = formAt w σ c f p + formAt w σ c g p := by
  unfold formAt
  split_ifs with hp
  · have hn := Slab_open.mem_nhds hp
    rw [show f + g = fun y => f y + g y from rfl, fderiv_add ((hf p hp).differentiableAt hn) ((hg p hp).differentiableAt hn)]
    simp only [ContinuousLinearMap.add_apply, smul_add, map_add, Finset.sum_add_distrib, Pi.add_apply]
    abel
  · simp

theorem formAt_smul (w : ℝ → ℝ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (a : ℝ) {f : Point → St}
    (hf : DifferentiableOn ℝ f Slab) (p : Point) :
    formAt w σ c (a • f) p = a • formAt w σ c f p := by
  unfold formAt
  split_ifs with hp
  · have hn := Slab_open.mem_nhds hp
    rw [show a • f = fun y => a • f y from rfl, fderiv_const_smul ((hf p hp).differentiableAt hn)]
    simp only [ContinuousLinearMap.smul_apply, smul_comm (w (p 3)) a, map_smul, Finset.smul_sum, smul_add,
      Pi.smul_apply]
  · simp

/-- The formula as a linear map on `Dsub k`, output read at `chart k m`. -/
def formW (k : ℕ) (w : ℝ → ℝ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) : Dsub k →ₗ[ℝ] MSource k where
  toFun u m := formAt w σ c (lift k (u : MState k)) (chart k m)
  map_add' u v := by
    funext m
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [lift_add]; exact formAt_add w σ c u.2 v.2 _
  map_smul' a u := by
    funext m
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    rw [lift_smul]; exact formAt_smul w σ c a u.2 _

/-- Linear extension to all of `MState k` of a map given on `Dsub k`. -/
def extendW (k : ℕ) (w : ℝ → ℝ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) : MState k →ₗ[ℝ] MSource k :=
  Classical.choose (LinearMap.exists_extend (formW k w σ c))

theorem extendW_eq (k : ℕ) (w : ℝ → ℝ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) {u : MState k}
    (hu : u ∈ Dsub k) : extendW k w σ c u = formW k w σ c ⟨u, hu⟩ := by
  have := Classical.choose_spec (LinearMap.exists_extend (formW k w σ c))
  exact congrArg (fun F => F ⟨u, hu⟩) this

/-- **The model operator** `L0 k σ c` (scaled derivatives `r ∂`, weight `rS`). Its type is the `Lm` binder of `D268`. -/
def L0 (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) : MState k →ₗ[ℝ] MSource k :=
  extendW k rS σ c

/-- (a) linearity is the type: `L0 k σ c` is a bundled `ℝ`-linear map; and on `Dsub k` it is the formula. -/
theorem L0_eq (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) {u : MState k} (hu : u ∈ Dsub k)
    (m : MPt k) : L0 k σ c u m = formAt rS σ c (lift k u) (chart k m) := by
  rw [L0, extendW_eq k rS σ c hu]; rfl

theorem L0_add (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (u v : MState k) :
    L0 k σ c (u + v) = L0 k σ c u + L0 k σ c v := map_add _ u v
theorem L0_smul (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (a : ℝ) (u : MState k) :
    L0 k σ c (a • u) = a • L0 k σ c u := map_smul _ a u

/-- First test: `L0` fills the `Lm` binder of `D268` (and of `KsetS`/`MWHypS`/`SeamProp268`). -/
def D268L0 (k : ℕ) (σ : Fin 4 → St →ₗ[ℝ] Val) (c : St →ₗ[ℝ] Val) (Gm : MSource k →ₗ[ℝ] MState k) :
    KWMW248.ModelMaps (MState k) (MSource k) := D268 k (L0 k σ c) Gm

end KWL0284
