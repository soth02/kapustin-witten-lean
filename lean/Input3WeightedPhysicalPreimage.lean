import Input3WeightedRawCut
import Input3WeightedRawEnergy
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWOneSided419 KWCut443 KWL0321
open Input3AllPeriodRealization (raw T_raw lift_raw)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Input3WeightedRawDescent

theorem mask_congr {k : ℕ} {F H : Point→St} (h : EqOn F H (Q0box k)) : mask k F=mask k H := by
  funext m;unfold mask;split_ifs with hp
  · rw [h hp]
  · rfl

/-- A single seam-preserving state works for every energy weight below μ. -/
theorem preimage {k : ℕ} {μ : ℝ} {U F : Point→St} (hc : ContDiffOn ℝ 1 U Slab)
    (hp : PeriodicInterior k U) (h : Bounds k μ U) (he : EqOn (lphysSlab U) F (Q0box k)) :
    EqOn (lift k (raw k U)) U Slab ∧ EqOn (T268 k (raw k U)) U (Q0box k) ∧
    raw k U∈HmuS1cut k μ ∧ (∀ lam : ℝ, lam<μ → raw k U∈XlamS1 k lam) ∧
    PhysLm0 k (raw k U)=mask k F :=
  ⟨lift_raw U hp,T_raw k U,cut hc hp h,fun _ hlt => energy hc hp h hlt,(raw_operator k U hc).trans (mask_congr he)⟩

/-- The original same-source form used by the 443 cut regularity selector. -/
theorem source_preimage {k : ℕ} {μ lam : ℝ} {U : Point→St} {s : MSource k}
    (hc : ContDiffOn ℝ 1 U Slab) (hp : PeriodicInterior k U) (h : Bounds k μ U) (hlt : lam<μ)
    (hs : ∀ m : MPt k, s m=if chart k m∈Q0box k then Input3Period.unpack (lphysSlab U (chart k m)) else 0) :
    ∃ z∈XlamS1 k lam, PhysLm0 k z=s ∧ z∈HmuS1cut k μ :=
  ⟨raw k U,energy hc hp h hlt,(raw_operator k U hc).trans (funext hs).symm,cut hc hp h⟩

end Input3WeightedRawDescent
