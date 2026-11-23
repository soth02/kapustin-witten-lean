import ActualNormalizedSource
import ActualConnectionBounds
import ActualNormalizedHiggsBounds

noncomputable section
namespace KWNormalizedInputBounds
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open KWActualLeadingSource KWActualRemainderJets KWActualSourceTransport KWActualSourceDifference
open KWActualFrameDerivative KWOrdinaryLeadingCancellation KWOrdinaryFrameFields
open KWMinimumTarget KWTargetBoundary KWActualNormalizedSource
open KWOrdinaryGeometryBounds KWActualConnectionBounds KWFiniteGeometryBounds
open KWTargetOrdinaryBound KWTargetScalarResidualInput KWOrdinaryTransitionRegion

private theorem triple_bound (c s : ℝ) (hc : c^2+s^2=1) : ‖triple c s‖≤1 := by
  have hca : |c|≤1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (c+1)],by nlinarith [sq_nonneg (c-1),sq_nonneg s]⟩
  have hsa : |s|≤1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (s+1)],by nlinarith [sq_nonneg (s-1),sq_nonneg c]⟩
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [triple,KWTargetFermiResidual.T,abs_neg]
  all_goals first | exact hca | exact hsa

private theorem spin_eq (d : Data) (s : Amplitude) (p : Point) :
    actualSpin d s p=spinVector (geometryJet d s p) := by
  ext i j
  fin_cases j <;> rfl

private theorem actual_spin_bound (d : Data) (s : Amplitude) (p : Point) :
    ‖actualSpin d s p‖≤‖geometryJet d s p‖ := by
  rw [spin_eq]
  exact spinVector_bound _

private theorem actual_spin_difference (d : Data) (s : Amplitude) (p : Point) :
    ‖actualSpin d s p-actualSpin d 0 p‖≤‖geometryJet d s p-geometryJet d 0 p‖ := by
  rw [spin_eq,spin_eq]
  exact spinVector_difference _ _

private theorem weight_bounds (beta y : ℝ) (hb1 : 1<beta) (hb2 : beta<2)
    (hy : 0<y) (hy1 : y≤1) :
    |heightWeight beta y|≤1 ∧ |y|≤1 ∧ |y^2/heightWeight beta y|≤1 := by
  have hpow (a : ℝ) (ha : 0≤a) : |y^a|≤1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hy.le a)]
    exact Real.rpow_le_one hy.le hy1 ha
  exact ⟨hpow _ (by linarith),by rwa [abs_of_pos hy],by
    rw [(normalization_power beta y hy).2]
    exact hpow _ (by linarith)⟩

/-- Bounded actual normalized inputs, with a uniform first-order amplitude
difference. Scalar values and their reference derivatives are held fixed.
Every bound is derived from actual geometry and the explicit thin scalar input. -/
theorem normalized_input_bounds (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (beta : ℝ) (hb1 : 1<beta) (hb2 : beta<2) (hj : ThinScalarJets d beta) :
    ∃eta:ℝ,0<eta ∧ eta<d.Y ∧ ∃rho:ℝ,0<rho ∧ ∃M:ℝ,0≤M ∧
      ∀s:Amplitude,amplitudeSize s<rho → ∀q∈ordinaryRegion d,∀y:ℝ,
        0<y → y<eta →
        ‖normalizedInput d beta s (extendPoint q y)‖≤M ∧
        ‖normalizedInput d beta s (extendPoint q y)-normalizedInput d beta 0 (extendPoint q y)‖
          ≤M*amplitudeSize s := by
  obtain ⟨ec,hec,hecY,rc,hrc,B,hB,hconn⟩:=connection_bounds d hd hs beta hb1 hb2 hj
  obtain ⟨eh,heh,_,H,hH,rh,hrh,hhiggs⟩:=
    KWActualNormalizedHiggsBounds.normalized_higgs_bounds d hd hs beta hb1 hb2 hj
  obtain ⟨A,hA,rg,hrg,hgeometry⟩:=ordinary_geometry_bounds d hd
  let M:=1+4*A+B+H
  have hM:0≤M:=by dsimp[M]; positivity
  have h1M:1≤M:=by dsimp[M]; linarith
  have h2AM:2*A≤M:=by dsimp[M]; linarith
  have h4AM:4*A≤M:=by dsimp[M]; linarith
  have hBM:B≤M:=by dsimp[M]; linarith
  have hHM:H≤M:=by dsimp[M]; linarith
  refine ⟨min ec (min eh 1),lt_min hec (lt_min heh zero_lt_one),
    (min_le_left _ _).trans_lt hecY,min rc (min rh rg),lt_min hrc (lt_min hrh hrg),M,hM,?_⟩
  intro s hsmall q hq y hy hyeta
  have hsc:=hsmall.trans_le (min_le_left _ _)
  have hsh:=hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsg:=hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hyc:=hyeta.trans_le (min_le_left _ _)
  have hyh:=hyeta.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy1: y≤1 := (hyeta.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hyY: y≤d.Y := (hyc.trans hecY).le
  let p:=extendPoint q y
  have hc:=hconn s hsc q hq y hy hyc
  have hh:=hhiggs s hsh q hq y hy hyh
  have hg:=hgeometry s hsg q hq y hy.le hyY
  have hamp:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
  have ho:boundaryPoint p∈ordinaryBoundary d:=by
    have he:boundaryPoint p=q:=by ext i; fin_cases i <;> rfl
    rw [he]
    exact ordinary_region_off_roots d hd hq
  have hk:‖actualSpin d s p‖≤A := (actual_spin_bound d s p).trans hg.1
  have hkdiff:‖actualSpin d s p-actualSpin d 0 p‖≤A*amplitudeSize s :=
    (actual_spin_difference d s p).trans hg.2
  have hC:‖frameStructure (actualSpin d s p)‖≤M :=
    (structure_bound _).trans ((mul_le_mul_of_nonneg_left hk (by norm_num)).trans h2AM)
  have hdiv:‖divergences (actualSpin d s p)‖≤M :=
    (divergence_bound _).trans ((mul_le_mul_of_nonneg_left hk (by norm_num)).trans h4AM)
  have hCdiff:‖frameStructure (actualSpin d s p)-frameStructure (actualSpin d 0 p)‖≤M*amplitudeSize s := by
    apply (structure_difference _ _).trans
    nlinarith [mul_le_mul_of_nonneg_left hkdiff (by norm_num : (0:ℝ)≤2),
      mul_le_mul_of_nonneg_right h2AM hamp]
  have hdivdiff:‖divergences (actualSpin d s p)-divergences (actualSpin d 0 p)‖≤M*amplitudeSize s := by
    apply (divergence_difference _ _).trans
    nlinarith [mul_le_mul_of_nonneg_left hkdiff (by norm_num : (0:ℝ)≤4),
      mul_le_mul_of_nonneg_right h4AM hamp]
  have hcb:=norm_prod_le_iff.mp hc.1
  have hcbb:=norm_prod_le_iff.mp hcb.2
  have hcdb:=norm_prod_le_iff.mp hc.2
  have hcdbb:=norm_prod_le_iff.mp hcdb.2
  have hpowers:=weight_bounds beta y hb1 hb2 hy hy1
  have hscale:=normalization_power beta y hy
  have hz:0≤M*amplitudeSize s:=mul_nonneg hM hamp
  constructor
  · simp only [normalizedInput,norm_prod_le_iff]
    refine ⟨hpowers.1.trans h1M,?_,hpowers.2.1.trans h1M,
      hpowers.2.2.trans h1M,hC,hdiv,hcb.1.trans hBM,
      (triple_bound _ _ (phase_unit d p ho)).trans h1M,?_,?_,?_⟩
    · exact hcbb.2.trans hBM
    · change ‖(heightWeight beta y/y) • connectionRemainder d s p‖≤M
      rw [hscale.1]
      exact hcbb.1.trans hBM
    · change ‖(heightWeight beta y/y) • higgsRemainder d p‖≤M
      rw [hscale.1]
      exact hh.1.trans hHM
    · exact hh.2.1.trans hHM
  · simp only [normalizedInput,Prod.mk_sub_mk,norm_prod_le_iff,sub_self,norm_zero]
    refine ⟨hz,?_,hz,hz,hCdiff,hdivdiff,?_,hz,?_,hz,?_⟩
    · exact hcdbb.2.trans (mul_le_mul_of_nonneg_right hBM hamp)
    · exact hcdb.1.trans (mul_le_mul_of_nonneg_right hBM hamp)
    · change ‖(heightWeight beta y/y) • connectionRemainder d s p-
          (heightWeight beta y/y) • connectionRemainder d 0 p‖≤_
      rw [hscale.1]
      exact hcdbb.1.trans (mul_le_mul_of_nonneg_right hBM hamp)
    · rw [←smul_sub]
      exact hh.2.2.trans (mul_le_mul_of_nonneg_right hHM hamp)

end KWNormalizedInputBounds
