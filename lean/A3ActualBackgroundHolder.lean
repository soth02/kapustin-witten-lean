import A3ActualBackgroundHolderChart
import A3ActualBackgroundHolderTransport
import A3ActualLowerScalarHolder
import A3TransportedOrdinaryAlgebra
import BentBoundaryPullback
noncomputable section
namespace KWA3ActualBackgroundHolder
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWA3HolderSpace KWA3InitialHolderData KWA3RotationPhysical
open KWA3ActualBackgroundHolderChart KWA3ActualBackgroundHolderTransport
open KWA3ActualSourceHolderPolynomial KWA3ActualLowerScalarHolder
open KWA4NahmPhysicalConnection KWA4NahmTau KWA3GaugeActualFirstJets
open KWA3TransportedOrdinaryAlgebra Set

theorem chartReference_pullback (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (p : Point) :
    correctionValue (correctionPullback (Function.invFun (collarMap d s)) (chartReference d s)) p=
      correctionValue (ordinaryReference d s) p := by
  apply Prod.ext
  · rfl
  · ext i k
    simp [correctionValue,correctionPullback,oneFormPullback,chartReference,ordinaryReference,physicalTau,
      inverse_collarMap_height d s hg.1.surjective,
      Finset.mul_sum,mul_assoc,mul_left_comm]

theorem actual_difference_pullback (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) (hp : p 3≤d.Y) :
    correctionValue (ordinaryReference d s-approximation d s) p=
      correctionValue (correctionPullback (Function.invFun (collarMap d s))
        (chartReference d s-collar d s)) p := by
  have ha := KWTargetBentBoundaryPullback.approximation_low d s hd p hp
  have hr := chartReference_pullback d s hg p
  change correctionValue (ordinaryReference d s) p-correctionValue (approximation d s) p=_
  rw [←hr,ha]
  ext i k <;> simp [correctionValue,correctionPullback,oneFormPullback,physicalCollar,
    mul_sub,Finset.sum_sub_distrib]

/-- One geometry radius precedes the bend and every physical ordinary
compact window. Only the finite named scalar import is consumed. Constants
are for the fixed bend; no amplitude-proportional Holder constant is claimed. -/
theorem small_actual_background_holder (d : Data) (hd : ValidData d) (beta : ℝ)
    (hI : KWPackagedScalarImport.I0 d beta) (hb1 : 1<beta) (hb2 : beta<2) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀K : Set BoundaryPoint,IsCompact K → K⊆physicalOrdinary d s →
        ∃eta : ℝ,0<eta ∧ eta≤1 ∧ eta≤d.Y ∧
          WeightedHolderOn (heightWindow K eta) (beta-1) (1/3:ℝ)
            (correctionValue (transportedDifference d s (approximation d s))) := by
  obtain ⟨rho,hrho,hgeom⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hsmall K hK ho
  have hg := (hgeom s hsmall).1
  let J := (inverseBoundary d s) '' K
  have hJ : IsCompact J := hK.image (inverseBoundary_smooth d s hg).continuous
  have hJo : J⊆ordinaryBoundary d := by
    rintro q ⟨p,hp,rfl⟩
    exact ho hp
  obtain ⟨e,he,he1,_hv,hgrad,hexp⟩ := compact_lower_scalar_holder d beta (by linarith) hI J hJ hJo
  let eta := min e d.Y
  have heta : 0<eta := lt_min he hd.2.2.2.2.1
  have heta1 : eta≤1 := (min_le_left _ _).trans he1
  have sub : heightWindow J eta⊆heightWindow J e :=
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_left _ _)⟩
  have hc := chart_difference_holder d hd s hg J hJ hJo eta beta heta1 hb2
    (weightedHolder_mono hgrad sub) (weightedHolder_mono hexp sub)
  have hc' : WeightedHolderOn (heightWindow J eta) (beta-1) (1/3:ℝ)
      (correctionValue (chartReference d s-collar d s)) := by
    apply weightedHolder_congr ?_ (weightedHolder_neg hc)
    intro p _
    change -(correctionValue (collar d s) p-correctionValue (chartReference d s) p)=_
    simp only [neg_sub]
    rfl
  have hpull := inverse_oneform_holder d s hg K hK eta heta1 (beta-1) (1/3:ℝ)
    (by norm_num) (by norm_num) (chartReference d s-collar d s) hc'
  have hphysical : WeightedHolderOn (heightWindow K eta) (beta-1) (1/3:ℝ)
      (correctionValue (ordinaryReference d s-approximation d s)) := by
    apply weightedHolder_congr ?_ hpull
    intro p hp
    exact (actual_difference_pullback d hd s hg p
      (hp.2.2.le.trans (min_le_right e d.Y))).symm
  refine ⟨eta,heta,heta1,min_le_right _ _,?_⟩
  exact normalize_holder d hd s hg K hK ho eta heta1 (beta-1) (1/3:ℝ)
    (by norm_num) (by norm_num) _ hphysical

end KWA3ActualBackgroundHolder
