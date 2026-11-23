import ISpecCoreIBP730
import ISpecCoreDensity730

set_option autoImplicit false
noncomputable section
namespace KWISpecJetClosable730
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWKerRealDomain722 KWKerRealISpec721
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

theorem curvatureTest_continuous (eta : Core) (i : Fin 3) :
    Continuous (fun p : Sphere => (2 * p.val i) • eta.val p) :=
  (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
    continuous_subtype_val)).smul (core_continuous eta)

noncomputable def curvatureTest (eta : Core) (i : Fin 3) : AngularL2 :=
  continuousL2 (fun p : Sphere => (2 * p.val i) • eta.val p)
    (curvatureTest_continuous eta i)

theorem ibp_inner (hibp : IBPLaw) (xi eta : Core) (i : Fin 3) :
    ⟪derivativeL2 xi i, coreL2 eta⟫_ℝ =
      -⟪coreL2 xi, derivativeL2 eta i⟫_ℝ + ⟪coreL2 xi, curvatureTest eta i⟫_ℝ := by
  simpa only [derivativeL2, coreL2, curvatureTest, continuousL2_inner,
    inner_smul_right, mul_comm] using hibp xi eta i

theorem jetClosable_of (hibp : IBPLaw) (hdense : CoreTestsSeparate) :
    KWKerRealDomain722.JetClosable := by
  intro s g hs hg
  funext i
  apply hdense (g i)
  intro eta
  have hl : Tendsto (fun n => ⟪derivativeL2 (s n) i, coreL2 eta⟫_ℝ)
      atTop (𝓝 ⟪g i, coreL2 eta⟫_ℝ) := (hg i).inner tendsto_const_nhds
  have hr : Tendsto (fun n =>
      -⟪coreL2 (s n), derivativeL2 eta i⟫_ℝ +
        ⟪coreL2 (s n), curvatureTest eta i⟫_ℝ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ⟪coreL2 (s n), derivativeL2 eta i⟫_ℝ)
        atTop (𝓝 ⟪(0 : AngularL2), derivativeL2 eta i⟫_ℝ) :=
      hs.inner tendsto_const_nhds
    have h2 : Tendsto (fun n => ⟪coreL2 (s n), curvatureTest eta i⟫_ℝ)
        atTop (𝓝 ⟪(0 : AngularL2), curvatureTest eta i⟫_ℝ) :=
      hs.inner tendsto_const_nhds
    simpa only [inner_zero_left, neg_zero, zero_add] using h1.neg.add h2
  have he : (fun n => ⟪derivativeL2 (s n) i, coreL2 eta⟫_ℝ) =
      (fun n => -⟪coreL2 (s n), derivativeL2 eta i⟫_ℝ +
        ⟪coreL2 (s n), curvatureTest eta i⟫_ℝ) :=
    funext (fun n => ibp_inner hibp (s n) eta i)
  rw [← he] at hr
  exact tendsto_nhds_unique hl hr

theorem inclusionInjective_of (hibp : IBPLaw) (hdense : CoreTestsSeparate) :
    KWKerRealDomain722.InclusionInjective :=
  KWKerRealISpecInjective726.inclusionInjective_of_jetClosable
    (jetClosable_of hibp hdense)

theorem jetClosable : KWKerRealDomain722.JetClosable :=
  jetClosable_of KWISpecCoreIBP730.ibpLaw KWISpecCoreDensity730.coreTestsSeparate

theorem inclusionInjective : KWKerRealDomain722.InclusionInjective :=
  KWKerRealISpecInjective726.inclusionInjective_of_jetClosable jetClosable

end KWISpecJetClosable730
