import NormalizedInputBounds
import SourceNormTransport

/-! The actual thin ordinary seven-row approximation error is first order
in the bending amplitude. Scalar order-two boundary decay and the scalar
PDE are visible, separate hypotheses; no source estimate is supplied. -/
noncomputable section
namespace KWActualThinSourceBound
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open KWMinimumTarget KWTargetBoundary KWTargetSource
open KWTargetScalarResidualInput KWOrdinaryTransitionRegion
open KWActualSourceDifference KWActualNormalizedSource KWNormalizedInputBounds

/-- Uniform ordinary boundary estimate for the literal approximation,
evaluated at the actual collar map. Constants precede every amplitude and
every positive-height ordinary reference point. This is a source estimate,
not an existence or inverse theorem. -/
theorem actual_thin_source_bound (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (beta : ℝ) (hb1 : 1<beta) (hb2 : beta<2)
    (hThin : ThinScalarJets d beta) :
    ∃eta:ℝ,0<eta ∧ eta<d.Y ∧ ∃rho:ℝ,0<rho ∧ ∃C:ℝ,0≤C ∧
      ∀s:Amplitude,amplitudeSize s<rho → ∀q∈ordinaryRegion d,∀y:ℝ,
        0<y → y<eta →
        ‖approximationSource d s (collarMap d s (extendPoint q y))‖
          ≤C*amplitudeSize s*y^(beta-2) := by
  obtain ⟨eta,heta,hetaY,ri,hri,M,hM,hinput⟩:=
    normalized_input_bounds d hd hs beta hb1 hb2 hThin
  obtain ⟨L,hL,hpoly⟩:=KWNormalizedSourcePolynomial.polynomial_lipschitz M
  obtain ⟨rs,hrs,hsource⟩:=small_bend_source_difference d hd hs hS1
  obtain ⟨rg,hrg,hgeometry⟩:=KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨eta,heta,hetaY,min ri (min rs rg),lt_min hri (lt_min hrs hrg),
    6*L*M,by positivity,?_⟩
  intro s hsmall q hq y hy hyeta
  have hsi:=hsmall.trans_le (min_le_left _ _)
  have hss:=hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsg:=hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hi0:amplitudeSize (0:Amplitude)<ri:=by simpa [amplitudeSize] using hri
  have hg0:amplitudeSize (0:Amplitude)<rg:=by simpa [amplitudeSize] using hrg
  have hgs:=(hgeometry s hsg).1
  have hgz:=(hgeometry 0 hg0).1
  let p:=extendPoint q y
  have hp:p∈halfSpace:=hy
  have hY:p 3<d.Y:=hyeta.trans hetaY
  have ho:boundaryPoint p∈ordinaryBoundary d:=by
    have he:boundaryPoint p=q:=by ext i; fin_cases i <;> rfl
    rw [he]
    exact ordinary_region_off_roots d hd hq
  have hin:=hinput s hsi q hq y hy hyeta
  have hin0:=(hinput 0 hi0 q hq y hy hyeta).1
  have he:heightWeight beta y • (actualFrameSource d s p-actualFrameSource d 0 p)=
      KWNormalizedSourcePolynomial.evaluate (normalizedInput d beta s p)-
        KWNormalizedSourcePolynomial.evaluate (normalizedInput d beta 0 p) := by
    change heightWeight beta (p 3) • (actualFrameSource d s p-actualFrameSource d 0 p)=_
    rw [smul_sub,actual_normalization d hs beta s hgs p hp ho,
      actual_normalization d hs beta 0 hgz p hp ho]
  have hn:‖heightWeight beta y • (actualFrameSource d s p-actualFrameSource d 0 p)‖
      ≤L*(M*amplitudeSize s) := by
    rw [he]
    exact (hpoly _ _ hin.1 hin0).trans (mul_le_mul_of_nonneg_left hin.2 hL)
  have ht:0<heightWeight beta y:=Real.rpow_pos_of_pos hy _
  have hpower:heightWeight beta y*y^(beta-2)=1 := by
    rw [heightWeight,←Real.rpow_add hy]
    ring_nf
    exact Real.rpow_zero _
  have hf:‖actualFrameSource d s p-actualFrameSource d 0 p‖
      ≤L*M*amplitudeSize s*y^(beta-2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hn
    apply (mul_le_mul_left ht).mp
    calc
      _≤L*(M*amplitudeSize s):=hn
      _=L*M*amplitudeSize s*(heightWeight beta y*y^(beta-2)):=by rw [hpower]; ring
      _=heightWeight beta y*(L*M*amplitudeSize s*y^(beta-2)):=by ring
  obtain ⟨_,h0,h1,h2⟩:=hgs.2.2.2.2.2.2 (boundaryPoint p)
  have hQ:=frameMatrix3_orthogonal d s (boundaryPoint p) h0 h1 h2
  rw [hsource s hss p hp hY]
  apply (KWSourceNormTransport.rotate_source_bound _
    (KWSourceNormTransport.orthogonal_entries _ hQ) _).trans
  calc
    _≤6*(L*M*amplitudeSize s*y^(beta-2)):=mul_le_mul_of_nonneg_left hf (by norm_num)
    _=(6*L*M)*amplitudeSize s*y^(beta-2):=by ring

end KWActualThinSourceBound
