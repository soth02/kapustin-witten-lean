import A3CoreCoerciveUniqueness
import A3CarrierDifference

noncomputable section
namespace KWA3DifferenceCoerciveUniqueness
open KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3OutputL2 KWA3StaticGraph KWA3CoreCoerciveUniqueness

/-- Only the difference belongs to the actual static graph. No L2
representative of a common forcing or of either separate equation is needed. -/
theorem difference_unique (d : Data) (hs : ScalarSmooth d) (nu C K r : ℝ)
    (hc : CoreLowerBound d hs nu C) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : ∀ X Y, ‖Q X X-Q Y Y‖ ≤ K*(‖X‖+‖Y‖)*‖X-Y‖)
    (hsmall : C*(‖D‖+2*K*r) < 1)
    (X Y : EnergyCarrier nu) (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r)
    (hg : (X-Y,-D (X-Y)-(Q X X-Q Y Y)) ∈ closedGraph d hs nu) : X=Y := by
  have hco := closed_graph_lower_bound d hs nu C hc (X-Y) _ hg
  have hnorm : ‖-D (X-Y)-(Q X X-Q Y Y)‖ ≤
      (‖D‖+2*K*r)*‖X-Y‖ := by
    calc
      _ ≤ ‖D (X-Y)‖+‖Q X X-Q Y Y‖ := by
        simpa only [norm_neg] using norm_sub_le (-D (X-Y)) (Q X X-Q Y Y)
      _ ≤ ‖D‖*‖X-Y‖+K*(‖X‖+‖Y‖)*‖X-Y‖ :=
        add_le_add (D.le_opNorm (X-Y)) (hQ X Y)
      _ ≤ (‖D‖+2*K*r)*‖X-Y‖ := by
        have hh : K*(‖X‖+‖Y‖) ≤ 2*K*r := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (X-Y))]
  have hfinal := hco.trans (mul_le_mul_of_nonneg_left hnorm hC)
  have hz : ‖X-Y‖=0 := by nlinarith [norm_nonneg (X-Y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Actual weight-zero A1 and A2 maps, with constants before amplitudes,
discharge every operator bound in the difference-only absorption criterion. -/
theorem actual_difference_unique (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) (C : ℝ) (hC : 0 ≤ C)
    (hc : CoreLowerBound d hI.smooth 0 C) :
    ∃ KD : ℝ, 0 ≤ KD ∧ ∃ KQ : ℝ, 0 ≤ KQ ∧ ∃ rho : ℝ, 0 < rho ∧
      ∀ s : Amplitude, amplitudeSize s ≤ rho →
      ∃ D : EnergyCarrier 0 →L[ℝ] OutputL2,
      ∃ Q : EnergyCarrier 0 →L[ℝ] EnergyCarrier 0 →L[ℝ] OutputL2,
        KWA3CarrierDifference.CoreRestriction d s 0 D ∧
        KWA2CompletedQuadratic.CoreRestriction d s 0 Q ∧
        ‖D‖ ≤ KD*amplitudeSize s ∧ ‖Q‖ ≤ KQ ∧
        ∀ r : ℝ, C*(KD*amplitudeSize s+2*KQ*r)<1 →
        ∀ X Y : EnergyCarrier 0, ‖X‖ ≤ r → ‖Y‖ ≤ r →
          (X-Y,-D (X-Y)-(Q X X-Q Y Y))∈closedGraph d hI.smooth 0 → X=Y := by
  obtain ⟨KD,hKD,rD,hrD,hD⟩ :=
    KWA3CarrierDifference.completed_carrier_difference d hd hI
  obtain ⟨KQ,hKQ,rQ,hrQ,hQ⟩ := KWA2CompletedQuadratic.completed_quadratic d hd
  refine ⟨5*KD,by positivity,KQ,hKQ,min rD rQ,lt_min hrD hrQ,?_⟩
  intro s hs
  obtain ⟨D,hDb,hDc,_⟩ := hD s (hs.trans (min_le_left _ _)) 0 (by norm_num)
  obtain ⟨Q,hQb,hQc,hQl⟩ := hQ s (hs.trans (min_le_right _ _)) 0 (by norm_num)
  have hDb' : ‖D‖ ≤ (5*KD)*amplitudeSize s := by simpa using hDb
  refine ⟨D,Q,hDc,hQc,hDb',hQb,?_⟩
  intro r hsmall X Y hX hY hg
  apply difference_unique d hI.smooth 0 C KQ r hc hC hKQ D Q hQl
    _ X Y hX hY hg
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right hDb' _) hC) hsmall

end KWA3DifferenceCoerciveUniqueness
