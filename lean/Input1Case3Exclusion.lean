import Input1Case3Data
import Input1Case3Physical
import Input1Case2Sector
import Input1PuncturedVanishing
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Input1StepBSectors Input1Case3Rows Input1Case3Physical Input1CapExtension
open Input1StepAProjection Input1UpperGraphGeometry1547
open scoped ContDiff Topology
namespace Input1Case3Exclusion

/-- The charged b and beta components and the neutral o component of the original
eigenfield vanish on the entire upper cone, including its axis. -/
theorem case3 (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda) (hu : lambda ≤ (3/2 : ℝ))
    (zeta : SourceHS735) (f0 : Sphere → V) (hf : MemLp f0 2 area)
    (hclass : hf.toLp f0 = sourceInclusion735 zeta) (H : E → V)
    (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hXi : ∀ x : Space, 0 < x 2 → Xi2 (Input1SameClass.cone lambda H) x = 0) :
    ∀ x : Space, 0 < x 2 → sector3 (Input1SameClass.cone lambda H x) = 0 := by
  let psi := Input1SameClass.cone lambda H
  have hP (x : Space) (hx : 0 < x 2) : P27 (psi x) = 0 := (P27_eq_zero_iff _).mpr
    (Input1StepAVanishing.stepA lambda hl hu zeta f0 hf hclass H hae hs hXi x hx)
  have hreg (q : Space) (hq : 0 < q 2) : ContDiffAt ℝ ∞ psi q :=
    hs.contDiffAt ((isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hq)
  have hG : ContDiffOn ℝ ∞ (G psi) domain := by
    intro q hq
    exact (embed.contDiff.contDiffAt.comp q
      (Input1Case3Data.smooth_at psi q (hreg q hq.1) (Input1Case2Embedding.nz q hq))).contDiffWithinAt
  have hhom (c : ℝ) (hc : 0 < c) (x : Space) (_ : x ∈ domain) :
      G psi (c • x) = c ^ (-(lambda-1)) • G psi x := by
    unfold G
    rw [Input1Case3Data.homogeneous lambda H c hc, map_smul]
  have hg : ∀ x ∈ domain, G psi x = 0 := by
    apply Input1PuncturedVanishing.vanish lambda hl hu _ hG hhom (equation psi hs hXi hP)
    · simp only [G,norm_embed]
      exact (Input1Case3Data.measurable psi hs).norm.pow 2
    · simp only [G,norm_embed]
      exact Input1Case3Data.collar_hardy lambda H f0 hf hae hs
    · simp only [G,norm_embed]
      exact Input1Case3Data.pole lambda hl hu zeta f0 hf hclass H hae hs hXi
  have hzero (x : Space) (hx : x ∈ domain) : qfun psi x = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_embed]; change ‖G psi x‖ = 0; rw [hg x hx,norm_zero]
  have cc : Continuous (fun v : V => sector3 v) := by
    change Continuous (fun v : V => (bm v,betam v,O v))
    simp only [← bm_eq, ← betam_eq, ← O_eq]
    exact (weight 0 1).continuous.prodMk ((weight 6 3).continuous.prodMk Input1Case23Vertical.middleAmplitude.continuous)
  apply Input1Case2Sector.continuous_zero_upper _ (cc.comp_continuousOn hs.continuousOn)
  intro x hx
  exact Input1Case3First.recover psi x hx.1 (Input1Case2Embedding.nz x hx) (hreg x hx.1) (hXi x hx.1) hP
    ((show ∀ᶠ y in 𝓝 x, y ∈ domain from Input1Case2Embedding.domain_near x hx).mono hzero)

end Input1Case3Exclusion
#print axioms Input1Case3Exclusion.case3
