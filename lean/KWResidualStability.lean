import KWResidualDifference
import A3UniquenessRadii
import Input1UnconditionalCoercivity
import ScalarUpgradePackage
import KnotJetAssembly

noncomputable section
open Set MeasureTheory Filter KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA3EnergyCarrier KWA3StaticGraph KWA3CoreCoerciveUniqueness KWA3ActualCarrier KWA3OutputL2
open KWA3ActualCarrierLinear KWA3SmoothCoreTools KWRegularityImports KWAlignedAugmentedSource
open KWA3UniquenessRadii
open scoped ENNReal
namespace KWNonlinearStability

private theorem absorb (d : Data) (hs : ScalarSmooth d) (C K r : ℝ)
    (hc : CoreLowerBound d hs 0 C) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (D : EnergyCarrier 0 →L[ℝ] OutputL2)
    (Q : EnergyCarrier 0 →L[ℝ] EnergyCarrier 0 →L[ℝ] OutputL2)
    (hQ : ∀ X Y, ‖Q X X-Q Y Y‖ ≤ K*(‖X‖+‖Y‖)*‖X-Y‖)
    (small : C*(‖D‖+2*K*r) ≤ 1/2) (X Y : EnergyCarrier 0)
    (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (S : OutputL2) (hg : (X-Y,S) ∈ closedGraph d hs 0) :
    ‖X-Y‖ ≤ 2*C*‖S+D (X-Y)+(Q X X-Q Y Y)‖ := by
  let F := S+D (X-Y)+(Q X X-Q Y Y)
  have hq := hQ X Y
  have a : ‖D (X-Y)+(Q X X-Q Y Y)‖ ≤ (‖D‖+2*K*r)*‖X-Y‖ := by
    calc
      _ ≤ ‖D (X-Y)‖ + ‖Q X X-Q Y Y‖ := norm_add_le _ _
      _ ≤ ‖D‖*‖X-Y‖ + K*(‖X‖+‖Y‖)*‖X-Y‖ := add_le_add (D.le_opNorm _) hq
      _ ≤ _ := by
        have b := mul_le_mul_of_nonneg_left (add_le_add hX hY) hK
        nlinarith [mul_le_mul_of_nonneg_right b (norm_nonneg (X-Y))]
  have sub : S = F - (D (X-Y)+(Q X X-Q Y Y)) := by dsimp [F]; abel
  have b : ‖S‖ ≤ ‖F‖ + (‖D‖+2*K*r)*‖X-Y‖ := by
    calc
      _ = ‖F - (D (X-Y)+(Q X X-Q Y Y))‖ := congrArg norm sub
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left a _)
  have c := (closed_graph_lower_bound d hs 0 C hc _ _ hg).trans (mul_le_mul_of_nonneg_left b hC)
  change ‖X-Y‖ ≤ 2*C*‖F‖
  nlinarith [mul_le_mul_of_nonneg_right small (norm_nonneg (X-Y))]

/-- Uniform quantitative control of actual finite-energy fields by their
nonlinear residual differences, with no integrability premise on either forcing. -/
theorem aligned (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ L : ℝ, 0 < L ∧ ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧
    ∀ s : Amplitude, amplitudeSize s < ρ → ValidGeometry d s ∧
    ∀ u v : Correction, SmoothCorrection u → SmoothCorrection v →
    energy u ≤ ENNReal.ofReal r → energy v ≤ ENNReal.ofReal r →
    ∃ F : OutputL2, RepresentsOutput (fun p => residual d 0 s u p - residual d 0 s v p) F ∧
      (energy (u-v)).toReal ≤ L*‖F‖ := by
  obtain ⟨C,hC,core⟩ := Input1Unconditional.core_lower_bound d hd hs
  let hI := KWScalarUpgradePackage.packaged_scalar_seven_fourths d hs
    KWActualScalarSchauder.actual_classical_scalar_schauder
    (KWKnotJetAssembly.actual_knots_estimate d hd.1 hs KWActualScalarSchauder.actual_classical_scalar_schauder)
  obtain ⟨KD,hKD,rd,hrd,hdif⟩ := KWA3CarrierDifference.completed_carrier_difference d hd hI.base
  obtain ⟨KQ,hKQ,rq,hrq,hquad⟩ := KWA2CompletedQuadratic.completed_quadratic d hd
  obtain ⟨rs,hrs,sub⟩ := residual_sub d hd hs.1
  let B := 5*KD
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨hb,hr⟩ := radii_positive C B KQ hC.le hB hKQ
  let r := competitorRadius C KQ
  have hr' : 0 ≤ r := hr.le
  refine ⟨2*C,by positivity,r,hr,min (min rd rq) (min rs (bendRadius C B)),
    lt_min (lt_min hrd hrq) (lt_min hrs hb),?_⟩
  intro s hs'
  have hmin := lt_min_iff.mp hs'
  obtain ⟨hg,he⟩ := sub s (lt_min_iff.mp hmin.2).1
  obtain ⟨D,hDb,hD,_⟩ := hdif s (lt_min_iff.mp hmin.1).1.le 0 le_rfl
  obtain ⟨Q,_,hQ,hQd⟩ := hquad s (lt_min_iff.mp hmin.1).2.le 0 le_rfl
  have hDb' : ‖D‖ ≤ B*amplitudeSize s := by simpa only [add_zero,mul_one,B] using hDb
  have small := uniform_absorption C B KQ (amplitudeSize s) hC.le hB hKQ
    (by unfold amplitudeSize; positivity) (lt_min_iff.mp hmin.2).2.le
  have hsm : C*(‖D‖+2*KQ*r) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hDb' _) hC.le).trans small
  refine ⟨hg,?_⟩
  intro u v hu hv eu ev
  have fu := eu.trans_lt ENNReal.ofReal_lt_top
  have fv := ev.trans_lt ENNReal.ofReal_lt_top
  let X := actualCarrier u hu fu
  let Y := actualCarrier v hv fv
  obtain ⟨S,hg',hrep⟩ := represented d hs s hg D hD Q hQ u v hu hv fu fv (he u v hu hv)
  refine ⟨_,hrep,?_⟩
  have hx : ‖X‖ ≤ r := by simpa only [max_eq_left hr'] using actualCarrier_norm_le u hu fu r eu
  have hy : ‖Y‖ ≤ r := by simpa only [max_eq_left hr'] using actualCarrier_norm_le v hv fv r ev
  have a := absorb d hs.1 C KQ r core hC.le hKQ D Q hQd hsm X Y hx hy S hg'
  simpa only [X,Y,← actualCarrier_sub,actualCarrier_norm] using a

end KWNonlinearStability
