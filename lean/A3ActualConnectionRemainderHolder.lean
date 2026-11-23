import A3ActualConnectionRemainderHolderSmooth
noncomputable section
namespace KWA3ActualConnectionRemainderHolder
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWActualLeadingSource KWOrdinaryFrameFields KWTargetScalarResidualInput
open KWA3ActualConnectionRemainderHolderSmooth KWA3ActualBackgroundHolderRatio
open KWA3ActualBackgroundHolderGeometry KWA3ActualBackgroundHolderAlgebra
open KWA3ActualSourceHolderPolynomial KWA3HolderSpace KWA3HolderWeight KWA3InitialHolderData
open Set
open scoped ContDiff

theorem connection_remainder_formula (d : Data) (s : Amplitude) (p : Point)
    (ho : p∈ordinaryCylinder d) :
    connectionRemainder d s p=
      (∑j:Fin 3,gradientError d p j • gradientCoefficient d s j p)+
      (boundaryModulus d (boundaryPoint p)/distanceProduct d p-1) • ratioSpin d s p := by
  have hm : boundaryModulus d (boundaryPoint p)≠0 := ne_of_gt ho
  have hD := ne_of_gt (product_positive d p ho)
  have hPr : Pr d (extendPoint (boundaryPoint p) 0)=Pr d p := rfl
  have hPi : Pi d (extendPoint (boundaryPoint p) 0)=Pi d p := rfl
  ext i k
  change (connectionCoefficients d s p i-leadingConnection d s p i) k=_
  rw [leading_connection_formula]
  fin_cases k <;>
    simp [connectionCoefficients,gradientCoefficient,gradientError,ratioSpin,
      Fin.sum_univ_three,boundaryT1,boundaryT2,M1,M2,KWTargetApproximation.T,
      div_eq_mul_inv,smul_eq_mul,hPr,hPi]
  all_goals try field_simp [hm,hD]
  all_goals ring

/-- Three literal040 slots on one supplied ordinary height window. The
only scalar premise is the already-constructed actual gradient Holder class.
No connection remainder or leading coefficient regularity is assumed. -/
theorem compact_connection_remainder_holder (d : Data) (hd : ValidData d)
    (s : Amplitude) (hg : ValidGeometry d s) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) (eta beta : ℝ)
    (he : eta≤1) (hb : beta<2)
    (hgrad : WeightedHolderOn (heightWindow K eta) (beta-1) (1/3:ℝ) (gradientError d)) :
    WeightedHolderOn (heightWindow K eta) (beta-1) (1/3:ℝ) (connectionRemainder d s) ∧
    WeightedHolderOn (heightWindow K eta) 0 (1/3:ℝ) (leadingConnection d s) ∧
    WeightedHolderOn (heightWindow K eta) 0 (1/3:ℝ)
      (fun p=>KWOrdinaryLeadingCancellation.triple (phaseC d p) (phaseS d p)) := by
  let Ω := heightWindow K eta
  have hΩ := heightWindow_height K eta he
  have hcoef {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Point→E) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f (ordinaryCylinder d)) :
      WeightedHolderOn Ω 0 (1/3:ℝ) f :=
    compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K) Ω f
      (ordinaryCylinder_open d) (closedHeightWindow_compact K hK) (fun _ hp=>ho hp.1)
      (hf.of_le (by simp)) (heightWindow_subset_closed K eta he) hΩ _ (by norm_num) (by norm_num)
  have hs := finite_coefficients_smooth d hd s hg
  have hsum : WeightedHolderOn Ω (beta-1) (1/3:ℝ)
      (fun p=>∑j:Fin 3,gradientError d p j • gradientCoefficient d s j p) := by
    apply weightedHolder_sum Finset.univ
    intro j _
    simpa only [add_zero] using weightedHolder_smul hΩ
      (weightedHolder_linear (ContinuousLinearMap.proj j) hgrad) (hcoef _ (hs.1 j))
  have hr := weightedHolder_height_shift hΩ 2 (hcoef _ (ratio_coefficient_smooth d))
  have hratio : WeightedHolderOn Ω (beta-1) (1/3:ℝ)
      (fun p=>boundaryModulus d (boundaryPoint p)/distanceProduct d p-1) := by
    apply weightedHolder_lower_weight hΩ (show beta-1≤(0:ℝ)+2 by linarith)
      (by norm_num) (by norm_num)
    apply weightedHolder_congr ?_ hr
    intro p hp
    simp only [smul_eq_mul,Real.rpow_two]
    exact (ratio_factorization d p (ho hp.1)).symm
  refine ⟨?_,hcoef _ hs.2.2.1,hcoef _ hs.2.2.2⟩
  have hprod : WeightedHolderOn Ω (beta-1) (1/3:ℝ)
      (fun p=>(boundaryModulus d (boundaryPoint p)/distanceProduct d p-1) • ratioSpin d s p) := by
    simpa only [add_zero] using weightedHolder_smul hΩ hratio (hcoef _ hs.2.1)
  apply weightedHolder_congr ?_ (weightedHolder_add hsum hprod)
  intro p hp
  exact (connection_remainder_formula d s p (ho hp.1)).symm

end KWA3ActualConnectionRemainderHolder
