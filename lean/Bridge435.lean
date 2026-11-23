import SlabC422
import SeamMD435
/-! Job 435, part (c) on the real carrier: SlabLimitData clause (1) from off-seam derivative Cauchy data.
The seam planes of the 2a-periodic lift are the tangential grid `p j = (2m+1) a k` (j < 3); the height
coordinate carries no seam. `grid_good` covers faces, edges and corners of this grid at once, so the only
remaining input is the OFF-seam uniform Cauchy property of the lift derivatives near each slab point:
`OffSeamChartCauchy`, the named residual that 401's `chart_limit_full` (convergence of `PhiD` on `Q0box`)
must be transferred into (identification of `lift` with `rS^mu • PhiF` on translates of `Q0box`, product
rule with `rS^mu`, periodic cover of `Slab \ SeamGrid`, and the `HmuQ`-Cauchy vs `MState` sequence). -/
noncomputable section
open Set Filter Topology

namespace KWSeam435S
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWSeam435

/-- Tangential seam values `(2m+1) a k` (coordinates 0,1,2); no seam in the height coordinate 3. -/
def seamZ (k : ℕ) : Fin 4 → Set ℝ := fun i => if i = 3 then ∅ else {c | ∃ m : ℤ, c = (2 * m + 1) * a k}

/-- The seam grid of the periodic lift. -/
def SeamGrid (k : ℕ) : Set Point := Grid (seamZ k)

theorem seamZ_isolated (k : ℕ) (i : Fin 4) : Isolated (seamZ k i) := by
  have ha := a_pos k
  refine isolated_of_sep (d := 2 * a k) (by linarith) fun z hz z' hz' hne => ?_
  by_cases h : i = 3
  · simp [seamZ, h] at hz
  · simp only [seamZ, h, if_false, mem_setOf_eq] at hz hz'
    obtain ⟨m, rfl⟩ := hz
    obtain ⟨m', rfl⟩ := hz'
    have hmm : m ≠ m' := fun e => hne (by rw [e])
    have h1 : (1:ℝ) ≤ |(m:ℝ) - m'| := by
      have := Int.one_le_abs (sub_ne_zero.2 hmm)
      exact_mod_cast this
    have e : (2 * (m:ℝ) + 1) * a k - (2 * m' + 1) * a k = 2 * a k * ((m:ℝ) - m') := by ring
    rw [e, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * a k)]
    nlinarith

/-- **Named residual** (the chart-to-lift transfer): near every slab point the lift derivatives are uniformly
Cauchy OFF the seam grid. -/
def OffSeamChartCauchy (k : ℕ) (u : ℕ → MState k) : Prop :=
  ∀ x ∈ Slab, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ Slab ∧
    UniformCauchySeqOn (fun n => fderiv ℝ (lift k (u n))) atTop (W \ SeamGrid k)

/-- **SlabLimitData clause (1)** from the off-seam residual and the `HmuS` seam clause of the members
(faces, edges and corners of the seam grid handled by `grid_good`). -/
theorem slab_clause1 (k : ℕ) (mu : ℝ) (u : ℕ → MState k) (hu : ∀ n, u n ∈ HmuS k mu)
    (hoff : OffSeamChartCauchy k u) :
    ∃ G' : Point → (Point →L[ℝ] KWA1BackgroundInteraction.State),
      TendstoLocallyUniformlyOn (fun n p => fderiv ℝ (lift k (u n)) p) G' atTop Slab := by
  refine ⟨fun x => limUnder atTop (fun n => fderiv ℝ (lift k (u n)) x), fun U hU x hx => ?_⟩
  obtain ⟨W, hWo, hxW, hWS, hcW⟩ := hoff x hx
  have hC := uniformCauchy_fderiv_extend hWo (fun y _ => grid_good (seamZ k) (seamZ_isolated k) y)
    (fun n => lift k (u n)) (fun n => ((hu n).1).mono hWS) hcW
  have hpt : ∀ y ∈ W, Tendsto (fun n => fderiv ℝ (lift k (u n)) y) atTop
      (𝓝 (limUnder atTop (fun n => fderiv ℝ (lift k (u n)) y))) :=
    fun y hy => (hC.cauchySeq hy).tendsto_limUnder
  exact ⟨W, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds hxW), hC.tendstoUniformlyOn_of_tendsto hpt U hU⟩

/-- Consumer form: the off-seam residual plus clause (2) (pointwise values, 401 res-2) give
`SlabLimitData`, hence `v ∈ HmuS` from `HmuG` via 422 `slab_limit_mem_HmuS`. -/
theorem slab_limit_data_of_offseam (k : ℕ) (mu : ℝ) (u : ℕ → MState k) (v : MState k)
    (hu : ∀ n, u n ∈ HmuS k mu) (hoff : OffSeamChartCauchy k u)
    (hval : ∀ p ∈ Slab, Tendsto (fun n => lift k (u n) p) atTop (𝓝 (lift k v p))) :
    KWSeam422C.SlabLimitData k u v :=
  ⟨slab_clause1 k mu u hu hoff, hval⟩

theorem mem_HmuS_of_offseam (k : ℕ) (mu : ℝ) (u : ℕ → MState k) (v : MState k)
    (hu : ∀ n, u n ∈ HmuS k mu) (hoff : OffSeamChartCauchy k u)
    (hval : ∀ p ∈ Slab, Tendsto (fun n => lift k (u n) p) atTop (𝓝 (lift k v p)))
    (hG : v ∈ HmuG k (1/3) mu) : v ∈ HmuS k mu :=
  KWSeam422C.slab_limit_mem_HmuS k mu u v hu (slab_limit_data_of_offseam k mu u v hu hoff hval) hG

end KWSeam435S
