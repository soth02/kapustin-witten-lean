import A3ActualScalarC1Jets
import A3ExponentialC1Bounds

noncomputable section
namespace KWA3ActualLowerScalarHolder
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarResidualInput KWActualRemainderJets KWA3ScalarCompactJets
open KWA3BufferedC1Holder KWA3ActualScalarC1Jets KWA3ExponentialC1Bounds
open KWA3HolderSpace KWA3InitialHolderData Set Metric

/-- Lower scalar Holder suppliers on arbitrary compact ordinary windows.
Only the existing named scalar import is consumed; no Schauder estimate is
needed below the Hessian. All three outputs use one constructed height. -/
theorem compact_lower_scalar_holder (d : Data) (beta : ℝ) (hb : 0 ≤ beta)
    (hI : KWPackagedScalarImport.I0 d beta)
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
      WeightedHolderOn (heightWindow K eta) beta (1/3) (scalarRemainder d) ∧
      WeightedHolderOn (heightWindow K eta) (beta-1) (1/3) (gradientError d) ∧
      WeightedHolderOn (heightWindow K eta) beta (1/3)
        (fun p => Real.exp (-scalarRemainder d p)-1) := by
  obtain ⟨r,hr,hbuf,hbo⟩ := compact_ordinary_buffer d K hK ho
  obtain ⟨C,hC,eta,heta,hjets⟩ := compact_scalar_jets d beta hb hI.secondOrder
    (cthickening r K) hbuf hbo
  let D := 4*C+4*(Real.exp C*C)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCD : C ≤ D := by dsimp [D]; nlinarith [Real.exp_pos C]
  have h4CD : 4*C ≤ D := by dsimp [D]; nlinarith [Real.exp_pos C]
  have hED : Real.exp C*C ≤ D := by dsimp [D]; nlinarith [Real.exp_pos C]
  have hE4D : Real.exp C*(4*C) ≤ D := by dsimp [D]; nlinarith
  have hraw (p : Point) (hp : boundaryPoint p ∈ cthickening r K)
      (hy : 0 < p 3) (hye : p 3 < min eta 1) :=
    actual_scalar_C1_bounds d hI.base.smooth beta C hC p hy (hbo hp)
      (hjets p hp hy (hye.trans_le (min_le_left _ _))).1
      (hjets p hp hy (hye.trans_le (min_le_left _ _))).2.1
      (hjets p hp hy (hye.trans_le (min_le_left _ _))).2.2
  have hexp (p : Point) (hp : boundaryPoint p ∈ cthickening r K)
      (hy : 0 < p 3) (hye : p 3 < min eta 1) :=
    exp_neg_C1 (scalarRemainder d) p beta C (4*C) hb hC hy
      (hye.le.trans (min_le_right _ _)) (hraw p hp hy hye).1.1
      (hraw p hp hy hye).1.2.1 (hraw p hp hy hye).1.2.2
  obtain ⟨t,ht,ht1,hv⟩ := weightedHolder_of_buffered_C1 K r (min eta 1) beta (1/3) D
    hr (lt_min heta zero_lt_one) (by norm_num) (by norm_num) hD (scalarRemainder d)
    (fun p hp hy hye => (hraw p hp hy hye).1.1)
    (fun p hp hy hye => ((hraw p hp hy hye).1.2.1).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hy.le _)))
    (fun p hp hy hye => ((hraw p hp hy hye).1.2.2).trans
      (mul_le_mul_of_nonneg_right h4CD (Real.rpow_nonneg hy.le _)))
  obtain ⟨u,hu,hu1,hg⟩ := weightedHolder_of_buffered_C1 K r (min eta 1) (beta-1) (1/3) D
    hr (lt_min heta zero_lt_one) (by norm_num) (by norm_num) hD (gradientError d)
    (fun p hp hy hye => (hraw p hp hy hye).2.1)
    (fun p hp hy hye => ((hraw p hp hy hye).2.2.1).trans
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hy.le _)))
    (fun p hp hy hye => by
      have hh := ((hraw p hp hy hye).2.2.2).trans
        (mul_le_mul_of_nonneg_right h4CD (Real.rpow_nonneg hy.le _))
      simpa only [show beta-1-1=beta-2 by ring] using hh)
  obtain ⟨v,hv0,hv1,he⟩ := weightedHolder_of_buffered_C1 K r (min eta 1) beta (1/3) D
    hr (lt_min heta zero_lt_one) (by norm_num) (by norm_num) hD
    (fun p => Real.exp (-scalarRemainder d p)-1)
    (fun p hp hy hye => (hexp p hp hy hye).1)
    (fun p hp hy hye => ((hexp p hp hy hye).2.1).trans
      (mul_le_mul_of_nonneg_right hED (Real.rpow_nonneg hy.le _)))
    (fun p hp hy hye => ((hexp p hp hy hye).2.2).trans
      (mul_le_mul_of_nonneg_right hE4D (Real.rpow_nonneg hy.le _)))
  refine ⟨min t (min u v),lt_min ht (lt_min hu hv0),
    (min_le_left _ _).trans ht1,?_,?_,?_⟩
  · exact weightedHolder_mono hv (fun p hp => ⟨hp.1,hp.2.1,
      hp.2.2.trans_le (min_le_left _ _)⟩)
  · exact weightedHolder_mono hg (fun p hp => ⟨hp.1,hp.2.1,
      hp.2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  · exact weightedHolder_mono he (fun p hp => ⟨hp.1,hp.2.1,
      hp.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)

end KWA3ActualLowerScalarHolder
