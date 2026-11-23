import ModelFieldDeriv722

set_option autoImplicit false
noncomputable section
namespace KWBochnerPairings722
open Set MeasureTheory
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealRadialClose719
open KWKerRealDomain722 KWModelFieldDeriv722
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-- Compact support makes these genuine integrals, without any X-bound premise. -/
theorem test_inner_integrable (f g : BochnerTest) :
    Integrable (fun q => ⟪f.val q, g.val q⟫_ℝ) spatialModelMeasure := by
  have hc : Continuous (fun q => ⟪f.val q, g.val q⟫_ℝ) :=
    f.property.1.continuous.inner g.property.1.continuous
  have hs : HasCompactSupport (fun q => ⟪f.val q, g.val q⟫_ℝ) := by
    apply f.property.2.1.mono
    intro q hq
    by_contra hz
    have hz : f.val q = 0 := not_ne_iff.mp hz
    exact hq (by simp only [hz, inner_zero_left])
  exact (hc.integrable_of_hasCompactSupport hs (μ := volume)).mono_measure
    Measure.restrict_le_self

theorem qD_integrable (f g : BochnerTest) :
    Integrable (fun q => ⟪D2 f q, D2 g q⟫_ℝ) spatialModelMeasure :=
  test_inner_integrable (XiTest f) (XiTest g)

theorem qGrad_integrable (f g : BochnerTest) :
    Integrable (fun q => ∑ i : Fin 3,
      ⟪nablaCartesian f.val q i, nablaCartesian g.val q i⟫_ℝ) spatialModelMeasure := by
  apply integrable_finset_sum
  intro i _
  exact test_inner_integrable ⟨_, nablaCartesian_closed i f.property⟩
    ⟨_, nablaCartesian_closed i g.property⟩

theorem qAd_integrable (f g : BochnerTest) :
    Integrable (fun q => ∑ i : Fin 3,
      ⟪diagonalAd (modelHiggs q i) (f.val q),
        diagonalAd (modelHiggs q i) (g.val q)⟫_ℝ) spatialModelMeasure := by
  apply integrable_finset_sum
  intro i _
  exact test_inner_integrable
    ⟨_, bracket_closed f.property _ (fun q hq => higgs_smooth_at hq i)⟩
    ⟨_, bracket_closed g.property _ (fun q hq => higgs_smooth_at hq i)⟩

theorem bracket_smooth_at {a b : Space → Space} {q : Space}
    (ha : ContDiffAt ℝ ∞ a q) (hb : ContDiffAt ℝ ∞ b q) :
    ContDiffAt ℝ ∞ (fun z => taubesBracket (a z) (b z)) q := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp q
  apply contDiffAt_pi.mpr
  intro j
  have hac (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp q ha
  have hbc (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp q hb
  fin_cases j <;> dsimp [taubesBracket] <;>
    exact (((hac _).mul (hbc _)).sub ((hac _).mul (hbc _))).const_smul (-2 : ℝ)

theorem curvature_smooth_at {q : Space} (hq : 0 < q 2) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => modelCurvature z i j) q := by
  exact (((connection_smooth_at hq j).fderiv_right (by simp)).clm_apply contDiffAt_const).sub
    (((connection_smooth_at hq i).fderiv_right (by simp)).clm_apply contDiffAt_const) |>.add
      (bracket_smooth_at (connection_smooth_at hq i) (connection_smooth_at hq j))

theorem higgsDeriv_smooth_at {q : Space} (hq : 0 < q 2) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => modelHiggsDeriv z i j) q := by
  exact (((higgs_smooth_at hq j).fderiv_right (by simp)).clm_apply contDiffAt_const).add
    (bracket_smooth_at (connection_smooth_at hq i) (higgs_smooth_at hq j))

theorem Xcoeff_smooth_at {q : Space} (hq : 0 < q 2) (r c : Fin 8) :
    ContDiffAt ℝ ∞ (fun z => Xcoeff z r c) q := by
  have hE1 := curvature_smooth_at hq 2 0
  have hE2 := curvature_smooth_at hq 2 1
  have hB := curvature_smooth_at hq 0 1
  have hA (i j : Fin 3) := higgsDeriv_smooth_at hq i j
  have hbr (i j : Fin 3) := bracket_smooth_at (higgs_smooth_at hq i) (higgs_smooth_at hq j)
  fin_cases r <;> fin_cases c <;> norm_num only [Xcoeff, Matrix.cons_val,
    Matrix.vecHead, Matrix.vecTail] <;>
    first
    | exact contDiffAt_const
    | exact hE1.const_smul _
    | exact hE2.const_smul _
    | exact hB.const_smul _
    | exact (hA _ _).neg
    | exact hA _ _
    | exact (hbr _ _).const_smul _
    | exact ((hbr _ _).const_smul _).sub (hB.const_smul _)
    | exact ((hbr _ _).const_smul _).add (hB.const_smul _)

theorem Xmatrix_smooth_at {q : Space} (hq : 0 < q 2)
    (r c : Fin 8 × Fin 3) : ContDiffAt ℝ ∞ (fun z => Xmatrix z r c) q := by
  have hc (j : Fin 3) := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp q
    (Xcoeff_smooth_at hq r.1 c.1)
  rcases r with ⟨r,i⟩
  rcases c with ⟨c,j⟩
  fin_cases i <;> fin_cases j <;> norm_num only [Xmatrix, adMatrix, Matrix.cons_val,
    Matrix.vecHead, Matrix.vecTail] <;>
    first | exact contDiffAt_const | exact contDiffAt_const.mul (hc _)

theorem Xop_apply (q : Space) (v : V) (r : Fin 8 × Fin 3) :
    KWBochnerModel721.Xop q v r = ∑ c, Xmatrix q r c * v c := by
  rfl

theorem Xop_test (g : BochnerTest) :
    IsRadialTest (fun q => KWBochnerModel721.Xop q (g.val q)) := by
  apply test_of_local g.property
  · intro q hq
    have hz : g.val q = 0 := by
      by_contra hn
      exact hq (subset_closure hn)
    rw [hz, map_zero]
  · intro q hq
    apply smooth_coordinates
    intro r
    simp only [Xop_apply]
    apply ContDiffAt.sum
    intro c _
    exact (Xmatrix_smooth_at (g.property.2.2 hq) r c).mul
      ((EuclideanSpace.proj c : V →L[ℝ] ℝ).contDiff.contDiffAt.comp q g.property.1.contDiffAt)

theorem qX_integrable (f g : BochnerTest) :
    Integrable (fun q => ⟪f.val q, KWBochnerModel721.Xop q (g.val q)⟫_ℝ)
      spatialModelMeasure :=
  test_inner_integrable f ⟨_, Xop_test g⟩

end KWBochnerPairings722
