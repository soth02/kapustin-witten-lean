import OrdinaryLeadingBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The supplied compact ordinary gradient estimate implies the missing
trace hypotheses. The estimate itself is not obtained from S1, S2, or S3. -/
noncomputable section
namespace KWTargetOrdinaryRates
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryTrace KWTargetOrdinaryLeading KWStaticKWReconstruction
open Filter Set
open scoped Topology

/-- All three actual scalar gradient errors, multiplied by height. -/
def scaledGradientError (d : Data) (q : BoundaryPoint) (y : ℝ) : Fin 3 → ℝ :=
  ![y*(gradient (U d) 0 (extendPoint q y)-referenceTangential d q 0),
    y*(gradient (U d) 1 (extendPoint q y)-referenceTangential d q 1),
    y*gradient (U d) 2 (extendPoint q y)-1]

/-- One exponent for the whole ordinary collar; the constants and height
threshold may depend on the compact set. No convergence is a premise. -/
def CompactScaledGradientBound (d : Data) (beta : ℝ) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
    ∃ C : ℝ, 0≤C ∧ ∃ eta : ℝ, 0<eta ∧
      ∀ q∈K, ∀ y : ℝ, 0<y → y<eta → ∀ j : Fin 3,
        |scaledGradientError d q y j| ≤ C*y^beta

private theorem power_eventually_small (C gamma : ℝ) (hg : 0<gamma)
    (epsilon : ℝ) (he : 0<epsilon) :
    ∀ᶠ y : ℝ in 𝓝[>] 0, C*y^gamma<epsilon := by
  have ht : Tendsto (fun y : ℝ => C*y^gamma) (𝓝[>] 0) (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 gamma (Or.inr hg.le)).tendsto
    have hm : Tendsto (fun y:ℝ => C*y^gamma) (𝓝[>] 0) (𝓝 (C*0^gamma)) :=
      tendsto_const_nhds.mul (hp.mono_left nhdsWithin_le_nhds)
    simpa [Real.zero_rpow (ne_of_gt hg)] using hm
  exact ht.eventually (eventually_lt_nhds he)

/-- Division by the positive height loses exactly one power. -/
theorem tangential_decay (d : Data) (q : BoundaryPoint) (y C beta : ℝ) (hy : 0<y)
    (h : ∀ j : Fin 3, |scaledGradientError d q y j|≤C*y^beta)
    (j : Fin 2) :
    |scalarTangential d q y j-referenceTangential d q j|≤C*y^(beta-1) := by
  have hj := h j.castSucc
  have hid : scaledGradientError d q y j.castSucc =
      y*(scalarTangential d q y j-referenceTangential d q j) := by
    fin_cases j <;> rfl
  rw [hid,abs_mul,abs_of_pos hy] at hj
  have he : C*y^beta/y=C*y^(beta-1) := by
    rw [Real.rpow_sub hy,Real.rpow_one]
    ring
  rw [← he]
  exact (le_div_iff₀ hy).mpr (by simpa [mul_comm] using hj)

theorem gradient_bound_implies_traces (d : Data) (beta : ℝ) (hb : 1<beta)
    (hbound : CompactScaledGradientBound d beta) :
    NormalDerivativeTrace d ∧ ScalarTangentialTrace d := by
  constructor
  · intro K hK ho
    obtain ⟨C,hC,eta,heta,hest⟩ := hbound K hK ho
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    have hs := power_eventually_small C beta (by linarith) epsilon hepsilon
    have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, y<eta :=
      (eventually_lt_nhds heta).filter_mono nhdsWithin_le_nhds
    filter_upwards [hs,hy,self_mem_nhdsWithin] with y hs hy hpos q hq
    have hh := hest q hq y hpos hy 2
    change |y*gradient (U d) 2 (extendPoint q y)-1|≤_ at hh
    simpa [Real.dist_eq,abs_sub_comm] using hh.trans_lt hs
  · intro K hK ho
    obtain ⟨C,hC,eta,heta,hest⟩ := hbound K hK ho
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    have hs := power_eventually_small C (beta-1) (by linarith) epsilon hepsilon
    have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, y<eta :=
      (eventually_lt_nhds heta).filter_mono nhdsWithin_le_nhds
    filter_upwards [hs,hy,self_mem_nhdsWithin] with y hs hy hpos q hq
    rw [dist_pi_lt_iff hepsilon]
    intro j
    have hh := tangential_decay d q y C beta hpos (hest q hq y hpos hy) j
    simpa [Real.dist_eq,abs_sub_comm] using hh.trans_lt hs

theorem gradient_bound_implies_ordinary_boundary (d : Data) (beta : ℝ) (hb : 1<beta)
    (hS3 : S3 d) (hbound : CompactScaledGradientBound d beta) :
    O1 d 0 (staticBackground d) ∧ O2 d 0 (staticBackground d) :=
  (ordinary_boundary_iff d hS3).mpr (gradient_bound_implies_traces d beta hb hbound)

/-- At the critical exponent beta=1, the scaled error can decay exactly as
height while the unscaled error remains one. This rules out dropping the
strict exponent threshold from the rate-to-trace argument. -/
theorem critical_exponent_control :
    (∀ y : ℝ, 0<y → y*(1:ℝ)≤y^(1:ℝ)) ∧
      ¬ Tendsto (fun y : ℝ => y^((1:ℝ)-1)) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro y _
    simp
  · intro h
    have hc : Tendsto (fun y : ℝ => y^((1:ℝ)-1)) (𝓝[>] 0) (𝓝 1) := by
      simp
    have hh := tendsto_nhds_unique h hc
    norm_num at hh

/-- The lost power is numerically substantive even for the regular beta=2
case. Retaining beta instead of beta-1 would be a false bound. -/
theorem lost_power_control : (1/2:ℝ)^((2:ℝ)-1) > (1/2:ℝ)^(2:ℝ) := by
  norm_num [Real.rpow_two]

end KWTargetOrdinaryRates
