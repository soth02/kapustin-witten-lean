import D7251
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# STATIC-SZA-PLANVV-BRIDGE-Lean (job static-sza-planvv-bridge-lean-267)

Lean twin of review 244 S2-S5: from scalar `PlanVV ℂ` (the Lean form of R-XF) and the 244 S1
coordinate unitary `W : L²(ℝ;K) ≃ ℓ²(ι; L²(ℝ))` (named Prop `CoordUnitary K`, a countable Hilbert
basis `b` with `(W g) k =ᵐ ⟪b k, g ·⟫`), prove `PlanVV K`.

* `lpMap U`: the coordinatewise unitary `(x_k) ↦ (U x_k)` on `ℓ²(ι; E)`.
* `planVV_of_scalar_coord`: `U_K := W ≫ lpMap U_ℂ ≫ W⁻¹`; the kernel clause (244 S4) is proved by moving
  the Bochner integral through `⟪b k, ·⟫` (`integral_inner`) and recombining the countably many
  coordinates (`ae_all_iff`, `HilbertBasis.repr` injective). Inner product conjugate-linear in the
  first slot (244 D2): coordinates are `⟪b k, ·⟫_ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace KWPlanVV267

/-- 244 S1 (coordinate unitary), stated exactly as a named Prop. -/
def CoordUnitary (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℂ K)
    (W : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) ≃ₗᵢ[ℂ]
      lp (fun _ : ι => MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) 2),
    ∀ (g : MeasureTheory.Lp K 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (k : ι),
      ((W g) k : ℝ → ℂ) =ᵐ[MeasureTheory.volume] fun t : ℝ => (inner (b k) ((g : ℝ → K) t) : ℂ)

section lpMap

variable {ι : Type} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coordinatewise image of an `ℓ²` family under a linear isometry equivalence. -/
noncomputable def lpMapFun (U : E ≃ₗᵢ[ℂ] E) (f : lp (fun _ : ι => E) 2) : lp (fun _ : ι => E) 2 :=
  ⟨fun i => U (f i), (memℓp_gen_iff (by norm_num)).2 (by
    simpa only [LinearIsometryEquiv.norm_map] using (memℓp_gen_iff (by norm_num)).1 (lp.memℓp f))⟩

theorem lpMapFun_apply (U : E ≃ₗᵢ[ℂ] E) (f : lp (fun _ : ι => E) 2) (i : ι) :
    lpMapFun U f i = U (f i) := rfl

/-- The coordinatewise unitary on `ℓ²(ι; E)`. -/
noncomputable def lpMap (U : E ≃ₗᵢ[ℂ] E) : lp (fun _ : ι => E) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι => E) 2 where
  toFun := lpMapFun U
  invFun := lpMapFun U.symm
  map_add' f g := lp.ext (funext fun i => by simp [lpMapFun_apply])
  map_smul' c f := lp.ext (funext fun i => by simp [lpMapFun_apply])
  left_inv f := lp.ext (funext fun i => by simp [lpMapFun_apply])
  right_inv f := lp.ext (funext fun i => by simp [lpMapFun_apply])
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    simp [lpMapFun_apply]

theorem lpMap_apply (U : E ≃ₗᵢ[ℂ] E) (f : lp (fun _ : ι => E) 2) (i : ι) :
    lpMap U f i = U (f i) := rfl

end lpMap

theorem norm_kernel (ξ t : ℝ) : ‖Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem integrable_kernel_smul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {g : ℝ → K} (hg : MeasureTheory.Integrable g) (ξ : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))) • g t) := by
  refine hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).smul hg.1) ?_
  exact Filter.Eventually.of_forall fun t => le_of_eq (by rw [norm_smul, norm_kernel, one_mul])

/-- The kernel clause, coordinatewise (244 S4): `⟪b, ∫ e • g⟫ = ∫ e • ⟪b, g⟫`. -/
theorem inner_kernel {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (v : K) {g : ℝ → K} (hg : MeasureTheory.Integrable g) (c : ℂ) (ξ : ℝ) :
    c • ∫ t : ℝ, Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))) • (inner v (g t) : ℂ) =
      (inner v (c • ∫ t : ℝ, Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))) • g t) : ℂ) := by
  rw [inner_smul_right, ← integral_inner (integrable_kernel_smul hg ξ) v, smul_eq_mul]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [inner_smul_right, smul_eq_mul]

/-- **planVV_of_scalar (i-)**: `PlanVV ℂ` and the 244 S1 coordinate unitary give `PlanVV K`. -/
theorem planVV_of_scalar_coord (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    (hC : KWSzaD7251.PlanVV ℂ) (hK : CoordUnitary K) : KWSzaD7251.PlanVV K := by
  obtain ⟨UC, hUC⟩ := hC
  obtain ⟨ι, hι, b, W, hW⟩ := hK
  refine ⟨W.trans ((lpMap UC).trans W.symm), fun g hg => ?_⟩
  set c : ℂ := (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) with hc
  have hWU : W (W.trans ((lpMap UC).trans W.symm) g) = lpMap UC (W g) := by
    simp [LinearIsometryEquiv.trans_apply]
  have hcoord : ∀ k : ι, ∀ᵐ ξ ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      (inner (b k) (((W.trans ((lpMap UC).trans W.symm) g) : ℝ → K) ξ) : ℂ) =
        inner (b k) (c • ∫ t : ℝ, Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))) • (g : ℝ → K) t) := by
    intro k
    have hgk : MeasureTheory.Integrable ((W g) k : ℝ → ℂ) :=
      (hg.const_inner (b k)).congr (hW g k).symm
    have h1 := hW (W.trans ((lpMap UC).trans W.symm) g) k
    rw [hWU, lpMap_apply] at h1
    filter_upwards [h1, hUC ((W g) k) hgk] with ξ hξ1 hξ2
    rw [← hξ1, hξ2, ← inner_kernel (b k) hg c ξ]
    congr 1
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hW g k] with t ht
    rw [ht]
  have hall := MeasureTheory.ae_all_iff.2 hcoord
  filter_upwards [hall] with ξ hξ
  apply b.repr.injective
  refine lp.ext (funext fun k => ?_)
  rw [b.repr_apply_apply, b.repr_apply_apply]
  exact hξ k

end KWPlanVV267
