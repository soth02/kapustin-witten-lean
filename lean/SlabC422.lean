import Seam272
import SeamOff422
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
/-! Job 422, part (c) at (i-): the slab-level seam-limit step on the typed 272 carriers, under ONE named Prop.
`SlabLimitData k u v` bundles (1) locally uniform convergence on the whole open slab `Slab` (seam planes
included) of the Frechet derivatives of the periodic lifts `lift k (u n)`, and (2) pointwise convergence of the
lifts to the lift of a representative `v` on `Slab`. Clause (1) is the multi-dimensional analogue of the
compiled 1-D `KWSeam422.uniformCauchy_extend_seam`; clause (2) is 401's res-2 (limit representative).
Under it, the limit representative satisfies the seam clause of `HmuS` (Seam272.lean:30). -/
noncomputable section
open Set Filter Topology

namespace KWSeam422C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

/-- The named residual Prop (clauses (1) and (2) above). -/
def SlabLimitData (k : ℕ) (u : ℕ → MState k) (v : MState k) : Prop :=
  (∃ G' : Point → (Point →L[ℝ] KWA1BackgroundInteraction.State),
      TendstoLocallyUniformlyOn (fun n p => fderiv ℝ (lift k (u n)) p) G' atTop Slab) ∧
    ∀ p ∈ Slab, Tendsto (fun n => lift k (u n) p) atTop (𝓝 (lift k v p))

/-- **(c) under `SlabLimitData`**: the limit representative's periodic lift is differentiable on `Slab`. -/
theorem slab_limit_differentiable (k : ℕ) (mu : ℝ) (u : ℕ → MState k) (v : MState k)
    (hu : ∀ n, u n ∈ HmuS k mu) (hP : SlabLimitData k u v) :
    DifferentiableOn ℝ (lift k v) Slab := by
  obtain ⟨⟨G', hG'⟩, hval⟩ := hP
  have hf : ∀ n, ∀ p ∈ Slab, HasFDerivAt (lift k (u n)) (fderiv ℝ (lift k (u n)) p) p :=
    fun n p hp => (((hu n).1 p hp).differentiableAt (Slab_open.mem_nhds hp)).hasFDerivAt
  intro p hp
  exact (hasFDerivAt_of_tendstoLocallyUniformlyOn Slab_open hG' hf hval hp).differentiableAt.differentiableWithinAt

/-- Consumer export: under `SlabLimitData`, membership of the limit in `HmuS` (Seam272.lean:30-32) reduces to
the 268 clause `HmuG` alone; the seam clause is supplied by `slab_limit_differentiable`. -/
theorem slab_limit_mem_HmuS (k : ℕ) (mu : ℝ) (u : ℕ → MState k) (v : MState k)
    (hu : ∀ n, u n ∈ HmuS k mu) (hP : SlabLimitData k u v) (hG : v ∈ HmuG k (1/3) mu) :
    v ∈ HmuS k mu :=
  ⟨slab_limit_differentiable k mu u v hu hP, hG⟩

/-- Joint-satisfiability witness: the constant sequence at the accepted nonzero `vH k mu ∈ HmuS k mu`
(272, Seam272.lean:214) satisfies every hypothesis of `slab_limit_differentiable`. -/
theorem slab_hyps_sat (k : ℕ) (mu : ℝ) :
    (∀ n : ℕ, (fun _ : ℕ => vH k mu) n ∈ HmuS k mu) ∧
      SlabLimitData k (fun _ => vH k mu) (vH k mu) := by
  refine ⟨fun _ => vH_in_HmuS k mu, ⟨⟨fun p => fderiv ℝ (lift k (vH k mu)) p, ?_⟩, fun p _ => tendsto_const_nhds⟩⟩
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall fun n x _ => by simpa using hε

end KWSeam422C
