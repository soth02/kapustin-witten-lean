import ActualLeadingSource
import ActualHiggsRemainderBounds
import ActualConnectionBounds
import FiniteGeometryBounds

/-! Uniform normalized bounds for the actual Higgs remainder and actual
directional jets. ThinScalarJets remains an explicit extra scalar input.
The amplitude difference comes from the actual frame directions; no source
bound, supplied jet array, or derivative interchange is assumed. -/
noncomputable section
namespace KWActualNormalizedHiggsBounds
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWTargetScalarResidualInput KWOrdinaryTransitionRegion KWOrdinaryFrameFields
open KWActualRemainderJets KWActualLeadingSource KWActualSourceTransport
open KWConnectionGeometryPolynomial KWFiniteGeometryBounds KWOrdinaryGeometryBounds
open KWStaticKWAlgebra
open KWStaticKWDerivatives (coordDeriv coordDeriv_eq)

private theorem normalized_bound {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v:V) (y a b C:ℝ) (hy:0<y) (hab:a+b=0) (hv:‖v‖≤C*y^b) :
    ‖y^a • v‖≤C := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hy a)]
  calc
    _≤y^a*(C*y^b):=mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hy.le a)
    _=C*(y^a*y^b):=by ring
    _=C:=by rw [←Real.rpow_add hy,hab,Real.rpow_zero,mul_one]

private theorem contract_smul (D:Fin 4→Point) (J:Jets) (r:ℝ) :
    contract D (r • J)=r • contract D J := by
  ext i j k
  simp [contract,Finset.mul_sum,mul_assoc,mul_left_comm]

private theorem jet_contraction (d:Data) (hs:ScalarSmooth d) (s:Amplitude)
    (p:Point) (hp:p∈halfSpace) (ho:boundaryPoint p∈ordinaryBoundary d) :
    directionalJets d s (higgsRemainder d) p=
      contract (frameDirection d s p) (higgsRemainderJet d p) := by
  funext i
  exact remainder_directional_jets d hs s p hp ho i

/-- One height, constant and amplitude radius are fixed before all amplitudes,
ordinary points and positive heights. Every jet is the actual canonical jet.
The third estimate is a parameter difference, with the scalar field held at
the same reference point. -/
theorem normalized_higgs_bounds (d:Data) (hd:ValidData d) (hs:ScalarSmooth d)
    (beta:ℝ) (hb1:1<beta) (hb2:beta<2) (hThin:ThinScalarJets d beta) :
    ∃eta:ℝ,0<eta ∧ eta<d.Y ∧ ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧
      ∀s:Amplitude,amplitudeSize s<rho → ∀q∈ordinaryRegion d,∀y:ℝ,
        0<y → y<eta →
        ‖y^(1-beta) • higgsRemainder d (extendPoint q y)‖≤C ∧
        ‖y^(2-beta) • directionalJets d s (higgsRemainder d) (extendPoint q y)‖≤C ∧
        ‖y^(2-beta) • (directionalJets d s (higgsRemainder d) (extendPoint q y)-
          directionalJets d 0 (higgsRemainder d) (extendPoint q y))‖≤C*amplitudeSize s := by
  obtain ⟨eta,heta,hetaY,B,hB,hH⟩:=
    KWActualHiggsRemainderBounds.higgs_bounds d hd hs beta hb1 hb2 hThin
  obtain ⟨A,hA,rg,hrg,hG⟩:=KWActualConnectionBounds.ordinary_geometry_bounds d hd
  obtain ⟨rf,hrf,hF⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  let C:=B+4*(A+1)*B+4*A*B
  have hC:0≤C:=by dsimp [C]; positivity
  have hBC:B≤C:=by dsimp [C]; nlinarith [mul_nonneg hA hB]
  have hDC:4*(A+1)*B≤C:=by dsimp [C]; nlinarith [mul_nonneg hA hB]
  have hDiffC:4*A*B≤C:=by dsimp [C]; nlinarith [mul_nonneg hA hB]
  refine ⟨eta,heta,hetaY,C,hC,min rg rf,lt_min hrg hrf,?_⟩
  intro s hsmall q hq y hy hyeta
  let p:=extendPoint q y
  have hp:p∈halfSpace:=hy
  have hproj:boundaryPoint p=q:=by ext i; fin_cases i <;> rfl
  have ho:boundaryPoint p∈ordinaryBoundary d:=by
    rw [hproj]
    exact ordinary_region_off_roots d hd hq
  have hsg:amplitudeSize s<rg:=hsmall.trans_le (min_le_left _ _)
  have hsf:amplitudeSize s<rf:=hsmall.trans_le (min_le_right _ _)
  have hzero:amplitudeSize (0:Amplitude)<rf:=by simpa [amplitudeSize] using hrf
  have hg:ValidGeometry d s:=(hF s hsf).1
  have hg0:ValidGeometry d 0:=(hF 0 hzero).1
  have hgeo:=hG s hsg q hq y hy.le (hyeta.trans hetaY).le
  have hscalar:=hH q hq y hy hyeta
  have hD:‖frameDirection d s p‖≤A+1:=by
    rw [←direction_actual d s hg p]
    apply (direction_bound _).trans
    exact max_le (hgeo.1.trans (by linarith)) (by linarith)
  have hDdiff:‖frameDirection d s p-frameDirection d 0 p‖≤A*amplitudeSize s:=by
    rw [←direction_actual d s hg p,←direction_actual d 0 hg0 p]
    exact (direction_difference _ _).trans hgeo.2
  have hJ:‖y^(2-beta) • higgsRemainderJet d p‖≤B:=by
    apply (pi_norm_le_iff_of_nonneg hB).mpr
    intro axis
    have hj:‖higgsRemainderJet d p axis‖≤B*y^(beta-2):=by
      have he:(fun i k=>coordDeriv (fun u=>higgsRemainder d u i k) p axis : Fields)=
          higgsRemainderJet d p axis:=by
        ext i k
        exact coordDeriv_eq (higgs_remainder_jets d hs p hp ho axis i k)
      rw [←he]
      exact hscalar.2 axis
    exact normalized_bound _ y (2-beta) (beta-2) B hy (by ring) hj
  have hjet:‖y^(2-beta) • directionalJets d s (higgsRemainder d) p‖≤4*(A+1)*B:=by
    rw [jet_contraction d hs s p hp ho,←contract_smul]
    apply (contract_bound _ _).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num)) hJ
      (norm_nonneg _) (by positivity)
  have hdifference:‖y^(2-beta) • (directionalJets d s (higgsRemainder d) p-
      directionalJets d 0 (higgsRemainder d) p)‖≤(4*A*B)*amplitudeSize s:=by
    rw [jet_contraction d hs s p hp ho,jet_contraction d hs 0 p hp ho,
      smul_sub,←contract_smul,←contract_smul]
    apply (contract_difference _ _ _).trans
    calc
      _≤4*(A*amplitudeSize s)*B:=mul_le_mul
        (mul_le_mul_of_nonneg_left hDdiff (by norm_num)) hJ (norm_nonneg _)
        (by dsimp [amplitudeSize]; positivity)
      _=(4*A*B)*amplitudeSize s:=by ring
  refine ⟨(normalized_bound _ y (1-beta) (beta-1) B hy (by ring) hscalar.1).trans hBC,
    hjet.trans hDC,hdifference.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hDiffC (by unfold amplitudeSize; positivity)

end KWActualNormalizedHiggsBounds
