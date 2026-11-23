import Seam272
/-! Job 370: MISS-FMU. Order-0 weighted carrier `F_mu = r^(mu-1) C_0^(0,gamma)` on the 268 chart recipe
(`C0Bound`, Carriers268.lean:110) and sup + Hoelder-quotient functionals. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWFmu370
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Order-0 weighted realization `r^(-(mu-1)) T f` on `Point`. -/
noncomputable def wt (k : ℕ) (mu : ℝ) (f : MPt k → E) : Point → E :=
  fun p => rS (p 3) ^ (-(mu - 1)) • TV k E f p

/-- (a) `F_mu = r^(mu-1) C_0^(0,gamma)`: order-0 `C0Bound` of the weighted realization. -/
noncomputable def FmuG (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (gamma mu : ℝ) :
    Set (MPt k → E) := {f | ∃ C : ℝ, 0 ≤ C ∧ C0Bound k gamma C (wt k mu f)}

noncomputable def FmuS (k : ℕ) (mu : ℝ) : Set (MSource k) := FmuG k KWAlignedAugmentedSource.Value (1/3) mu

/-- First test: the 272 witness `vH k mu` (state-valued) lies in the order-0 carrier at weight `mu + 1`. -/
theorem Hmu_sub_FmuG (k : ℕ) (mu : ℝ) : Hmu k mu ⊆ FmuG k KWA1BackgroundInteraction.State (1/3) (mu + 1) := by
  intro v hv
  obtain ⟨-, C, hC, hb, -⟩ := hv
  refine ⟨C, hC, ?_⟩
  have e : wt k (mu + 1) v = fun p : Point => (rS (p 3)) ^ (-mu) • T268 k v p := by
    funext p; simp only [wt, T268]; congr 2; ring
  rw [e]; exact hb

theorem vH_in_FmuG (k : ℕ) (mu : ℝ) : vH k mu ∈ FmuG k KWA1BackgroundInteraction.State (1/3) (mu + 1) :=
  Hmu_sub_FmuG k mu (HmuS_sub k mu (vH_in_HmuS k mu))

end KWFmu370
