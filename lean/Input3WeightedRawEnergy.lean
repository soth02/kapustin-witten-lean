import Input3WeightedEnergyDensity
import Input3HeightPowerIntegral
open Set MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWOneSided419
open Input3AllPeriodRealization (raw T_raw lift_raw)
set_option autoImplicit false
noncomputable section
namespace Input3WeightedRawDescent

theorem energy {k : ℕ} {μ lam : ℝ} {U : Point→St} (hc : ContDiffOn ℝ 1 U Slab)
    (hp : PeriodicInterior k U) (h : Bounds k μ U) (hlt : lam<μ) : raw k U∈XlamS1 k lam := by
  let e := 2*(μ-lam)-1
  have hh : -1<e := by dsimp only [e];linarith
  obtain ⟨D,hD,hd⟩ := density h lam
  have hi := (height_power k e hh).const_mul D
  have hn : 0 ≤ᵐ[volume.restrict (Q0box k)] (fun p : Point => D*(p 3)^e) := by
    filter_upwards [ae_restrict_mem (KWL0321.Q0box_open k).measurableSet] with p hh
    exact mul_nonneg hD (Real.rpow_nonneg hh.2.1.le _)
  refine ⟨(hc.differentiableOn le_rfl).congr (lift_raw U hp),
    ((hc.differentiableOn le_rfl).mono (fun _ h => h.2)).congr (T_raw k U),?_⟩
  apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral)
  apply setLIntegral_mono' (KWL0321.Q0box_open k).measurableSet
  intro p hh;exact ENNReal.ofReal_le_ofReal (hd p hh)

end Input3WeightedRawDescent
