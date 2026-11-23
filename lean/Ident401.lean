import Diff401
/-! Job 401, route (A) identification stage: the scaled derivatives of the chart limit `F` are the uniform
limits of the scaled derivatives `hD i` of the sequence, on `Q0box`. Seam matching, Hoelder bounds of
the limit and a limit representative in `MState k` are NOT addressed; `HmuQBanach` is NOT discharged. -/
noncomputable section
open scoped Classical Topology
open Filter Set
set_option linter.unusedSectionVars false

namespace KWHmu401
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370 KWFmu387 KWHmu396

/-- Pointwise: `hD i` of the sequence converges to the scaled derivative of the chart limit. -/
theorem limit_hD {k : ℕ} {mu : ℝ} (u : ℕ → HmuQ k mu) (hu : CauchySeq u) (F : Point → St)
    (hF : ∀ p ∈ Q0box k, Tendsto (fun n => PhiF k mu (u n) p) atTop (𝓝 (F p))) (i : Fin 4)
    {p : Point} (hp : p ∈ Q0box k) :
    Tendsto (fun n => PhiD k mu i (u n) p) atTop (𝓝 (rS (p 3) • fderiv ℝ F p (Pi.single i 1))) := by
  have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
  have hδ : 0 < rS (p 3) / 2 := by positivity
  have hpS : p ∈ Sd k (rS (p 3) / 2) := ⟨hp, show rS (p 3) / 2 < rS (p 3) by linarith⟩
  obtain ⟨G, hG⟩ := unif_limit (s := Sd k (rS (p 3) / 2)) (K := 4 / (rS (p 3) / 2))
    (fun x q => fderiv ℝ (PhiF k mu x) q) (fun x y q hq => fderiv_PhiF_sub x y hq.1)
    (fun x q hq => fderiv_PhiF_le x hq hδ) (by positivity) u hu
  have hd := hasFDerivAt_of_tendstoUniformlyOn (Sd_open k _) hG
    (fun n q hq => (PhiF_diff (u n) hq.1).hasFDerivAt) (fun q hq => hF q hq.1) hpS
  rw [hd.fderiv]
  have ht : Tendsto (fun n => fderiv ℝ (PhiF k mu (u n)) p) atTop (𝓝 (G p)) := hG.tendsto_at hpS
  exact (((ContinuousLinearMap.apply ℝ St (Pi.single i (1:ℝ) : Point)).continuous.tendsto _).comp ht).const_smul
    (rS (p 3))

/-- (R-A chart stage, packaged) every Cauchy sequence of `H_mu` classes has a chart limit `F` on `Q0box`:
the weighted fields converge uniformly to `F`, `F` is differentiable on `Q0box`, and each scaled derivative
`hD i` converges uniformly on `Q0box` to `r • dF(e_i)`, the scaled derivative of `F`. -/
theorem chart_limit_full {k : ℕ} {mu : ℝ} (u : ℕ → HmuQ k mu) (hu : CauchySeq u) :
    ∃ F : Point → St, TendstoUniformlyOn (fun n => PhiF k mu (u n)) F atTop (Q0box k) ∧
      DifferentiableOn ℝ F (Q0box k) ∧
      ∀ i : Fin 4, TendstoUniformlyOn (fun n => PhiD k mu i (u n))
        (fun p => rS (p 3) • fderiv ℝ F p (Pi.single i 1)) atTop (Q0box k) := by
  obtain ⟨F, hF⟩ := (chart_limits u hu).1
  have hFp : ∀ p ∈ Q0box k, Tendsto (fun n => PhiF k mu (u n) p) atTop (𝓝 (F p)) := fun p hp => hF.tendsto_at hp
  refine ⟨F, hF, limit_differentiableOn u hu F hFp, fun i => ?_⟩
  obtain ⟨G, hG⟩ := (chart_limits u hu).2 i
  exact hG.congr_right fun p hp => tendsto_nhds_unique (hG.tendsto_at hp) (limit_hD u hu F hFp i hp)

end KWHmu401
