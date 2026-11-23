import Input1EulerRay076
import Input1StepAAdProd066
import AngularClosure719
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped ContDiff Topology
namespace Input1Sphere2B075

theorem sum_radial_W (lambda : ℝ) (G : Space → V)
    (hG : ContDiffOn ℝ ∞ G {x : Space | 0 < x 2})
    (hhom : ∀ c : ℝ, 0 < c → ∀ y : Space, 0 < y 2 → G (c • y) = c ^ (-lambda) • G y)
    (p : Space) (hp : 0 < p 2) (hp1 : ‖p‖ = 1) :
    ∑ j : Fin 3, p j • fderiv ℝ (fun x : Space => nablaCartesian G x j + (lambda * x j) • G x) p p =
      (2 * lambda) • G p := by
  let W (j : Fin 3) (x : Space) := nablaCartesian G x j + (lambda * x j) • G x
  have hopen : IsOpen {x : Space | 0 < x 2} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hreg (x : Space) (hx : 0 < x 2) : ContDiffAt ℝ ∞ G x :=
    hG.contDiffAt (hopen.mem_nhds hx)
  have hGp := (hreg p hp).differentiableAt (by simp)
  have hW (j : Fin 3) : DifferentiableAt ℝ (W j) p := by
    have hpartial : DifferentiableAt ℝ (fun x => fderiv ℝ G x (sigma j)) p :=
      ((hreg p hp).fderiv_right (m := ∞) (by simp) |>.differentiableAt (by simp)).clm_apply
        (differentiableAt_const (sigma j))
    have ha := (KWKerRealRadialClose719.connection_smooth_at hp j).differentiableAt (by simp)
    exact (hpartial.add (Input1StepAAdProd066.diagonalAd_fderiv _ G p (sigma j) ha hGp).1).add
      ((((EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt).const_mul lambda).smul hGp)
  have hunit : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have hh : ‖p‖ ^ 2 = 1 ^ 2 := congrArg (fun a : ℝ => a ^ 2) hp1
    rw [PiLp.norm_sq_eq_of_L2] at hh
    simpa only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, one_pow] using hh
  have hcontract (c : ℝ) (hc : 0 < c) :
      (∑ j : Fin 3, (c * p j) • W j (c • p)) =
        (lambda * (c^2 - 1)) • G (c • p) := by
    have hcp : 0 < (c • p) 2 := mul_pos hc hp
    have eu := Input1EulerCov074.euler_cov lambda G (c • p)
      ((hreg _ hcp).differentiableAt (by simp)) (fun s hs => hhom s hs _ hcp)
    change (∑ j : Fin 3, (c * p j) • nablaCartesian G (c • p) j) = _ at eu
    simp only [W, smul_add, Finset.sum_add_distrib, eu, smul_smul, ← Finset.sum_smul, ← add_smul]
    congr 1
    change -lambda + (∑ j : Fin 3, c * p j * (lambda * (c * p j))) = _
    rw [Fin.sum_univ_three]
    linear_combination lambda * c^2 * hunit
  have hWzero : (∑ j : Fin 3, p j • W j p) = 0 := by
    simpa using hcontract 1 zero_lt_one
  have hray : HasDerivAt (fun c : ℝ => c • p) p 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const p
  have hwc (j : Fin 3) : HasDerivAt (fun c : ℝ => W j (c • p)) (fderiv ℝ (W j) p p) 1 := by
    have hj : HasFDerivAt (W j) (fderiv ℝ (W j) p) ((1:ℝ) • p) := by
      simpa using (hW j).hasFDerivAt
    exact hj.comp_hasDerivAt 1 hray
  have hleft : HasDerivAt (fun c : ℝ => ∑ j : Fin 3, (c * p j) • W j (c • p))
      (∑ j : Fin 3, p j • fderiv ℝ (W j) p p) 1 := by
    have ht (j : Fin 3) := (((hasDerivAt_id (1:ℝ)).mul_const (p j)).smul (hwc j))
    simpa only [id_eq, one_mul, one_smul, Finset.sum_add_distrib, hWzero, add_zero]
      using (HasDerivAt.sum (u := Finset.univ) (fun j _ => ht j))
  have hg' : HasDerivAt (fun c : ℝ => G (c • p)) (fderiv ℝ G p p) 1 := by
    have hj : HasFDerivAt G (fderiv ℝ G p) ((1:ℝ) • p) := by simpa using hGp.hasFDerivAt
    exact hj.comp_hasDerivAt 1 hray
  have hscalar : HasDerivAt (fun c : ℝ => lambda * (c^2 - 1)) (2*lambda) 1 := by
    convert ((((hasDerivAt_id (1:ℝ)).pow 2).sub_const 1).const_mul lambda) using 1
    simp
    ring
  have hright : HasDerivAt (fun c : ℝ => (lambda * (c^2-1)) • G (c • p)) ((2*lambda) • G p) 1 := by
    simpa using hscalar.smul hg'
  have he : (fun c : ℝ => ∑ j : Fin 3, (c * p j) • W j (c • p)) =ᶠ[𝓝 1]
      (fun c : ℝ => (lambda * (c^2-1)) • G (c • p)) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with c hc using hcontract c hc
  exact hleft.deriv.symm.trans (he.deriv_eq.trans hright.deriv)

end Input1Sphere2B075

