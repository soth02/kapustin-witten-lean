import RadialDefinitions718
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped ContDiff Topology
namespace Input1EulerCov074

theorem euler_fderiv (lambda : ℝ) (G : Space → V) (x : Space)
    (hG : DifferentiableAt ℝ G x)
    (hhom : ∀ c : ℝ, 0 < c → G (c • x) = c ^ (-lambda) • G x) :
    fderiv ℝ G x x = (-lambda) • G x := by
  have hray : HasDerivAt (fun c : ℝ => c • x) x 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have hl : HasDerivAt (fun c : ℝ => G (c • x)) (fderiv ℝ G x x) 1 := by
    have hh : HasFDerivAt G (fderiv ℝ G x) ((1:ℝ) • x) := by simpa using hG.hasFDerivAt
    exact hh.comp_hasDerivAt 1 hray
  have hr : HasDerivAt (fun c : ℝ => c ^ (-lambda) • G x) ((-lambda) • G x) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := -lambda) (Or.inl one_ne_zero)).smul_const (G x)
  have he : (fun c : ℝ => G (c • x)) =ᶠ[𝓝 1] (fun c : ℝ => c ^ (-lambda) • G x) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with c hc using hhom c hc
  exact hl.deriv.symm.trans (he.deriv_eq.trans hr.deriv)

theorem euler_cov (lambda : ℝ) (G : Space → V) (x : Space)
    (hG : DifferentiableAt ℝ G x)
    (hhom : ∀ c : ℝ, 0 < c → G (c • x) = c ^ (-lambda) • G x) :
    ∑ u : Fin 3, x u • nablaCartesian G x u = (-lambda) • G x := by
  let L : Space →ₗ[ℝ] V :=
    { toFun := fun a => diagonalAd a (G x)
      map_add' := by intro a b; ext ⟨i,j⟩; fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring
      map_smul' := by intro r a; ext ⟨i,j⟩; fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring }
  have hb : ∑ i : Fin 3, x i • sigma i = x := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three, sigma, EuclideanSpace.single_apply]
  have hc : (∑ i : Fin 3, x i • diagonalAd (modelConnection x i) (G x)) = 0 := by
    change ∑ i : Fin 3, x i • L (modelConnection x i) = 0
    simp_rw [← L.map_smul]
    rw [← map_sum, modelConnection_radial_zero, map_zero]
  simp only [nablaCartesian, smul_add, Finset.sum_add_distrib, hc, add_zero]
  simp_rw [← map_smul]
  rw [← map_sum, hb, euler_fderiv lambda G x hG hhom]

end Input1EulerCov074

