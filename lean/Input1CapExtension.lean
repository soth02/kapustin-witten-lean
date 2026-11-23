import Input1StepALimitApplication
import Input1SphereEq075
import Input1Case2Quotient
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Input1StepACutoff Input1Case2Quotient
open scoped ContDiff Topology
namespace Input1CapExtension

def rho (x : Space) : ℝ := (x 0 ^ 2 + x 1 ^ 2) / ‖x‖^2
def domain := {x : Space | 0 < x 2 ∧ 0 < rho x}

theorem rho_smooth (x : Space) (hx : 0 < x 2) : ContDiffAt ℝ ∞ rho x := by
  have h0 : x ≠ 0 := by rintro rfl; simp at hx
  exact (((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).contDiff.contDiffAt.pow 2).add
    ((EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).contDiff.contDiffAt.pow 2)).div
    (contDiffAt_id.norm ℝ h0 |>.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))

theorem rho_on_sphere (p : Sphere) : rho p.val = 1 - tau p ^ 2 := by
  rw [← horizontal_sq p, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [rho, horizontal, mem_sphere_zero_iff_norm.mp p.property]
  ring

theorem rho_smul (x : Space) (c : ℝ) (hc : 0 < c) : rho (c • x) = rho x := by
  simp only [rho, norm_smul, Real.norm_eq_abs, abs_of_pos hc, PiLp.smul_apply, smul_eq_mul, mul_pow]
  rw [← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

def ext (s : ℝ) (G : Space → V) (x : Space) : V := chi s (rho x) • G x

theorem ext_smooth (s : ℝ) (hs : 0 < s) (G : Space → V) (hG : ContDiffOn ℝ ∞ G domain) :
    ContDiffOn ℝ ∞ (ext s G) {x : Space | 0 < x 2} := by
  intro x hx
  have hr := rho_smooth x hx
  by_cases hp : 0 < rho x
  · have hdom : domain ∈ 𝓝 x := inter_mem
      ((isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hx)
      (hr.continuousAt (Ioi_mem_nhds hp))
    exact (((chi_smooth s).contDiffAt.comp x hr).smul (hG.contDiffAt hdom)).contDiffWithinAt
  · have hnear : ext s G =ᶠ[𝓝 x] fun _ => (0 : V) := by
      have he : ∀ᶠ y in 𝓝 x, rho y < s := hr.continuousAt (Iio_mem_nhds (lt_of_le_of_lt (le_of_not_gt hp) hs))
      filter_upwards [he] with y hy
      simp only [ext, chi_zero hs hy.le, zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq hnear).contDiffWithinAt

theorem ext_hom (d s : ℝ) (G : Space → V)
    (h : ∀ c : ℝ, 0 < c → ∀ x ∈ domain, G (c • x) = c ^ d • G x)
    (hs : 0 < s) (c : ℝ) (hc : 0 < c) (x : Space) (hx : 0 < x 2) :
    ext s G (c • x) = c ^ d • ext s G x := by
  simp only [ext,rho_smul x c hc]
  by_cases hp : 0 < rho x
  · rw [h c hc x ⟨hx,hp⟩,smul_comm]
  · simp [chi_zero hs ((le_of_not_gt hp).trans hs.le)]

theorem ext_germ (s : ℝ) (hs : 0 < s) (G : Space → V) (x : Space)
    (hx : 0 < x 2) (hh : 2*s < rho x) : ext s G =ᶠ[𝓝 x] G := by
  have he : ∀ᶠ y in 𝓝 x, 2*s < rho y := (rho_smooth x hx).continuousAt (Ioi_mem_nhds hh)
  filter_upwards [he] with y hy
  simp only [ext,chi_one hs hy.le,one_smul]

/-- Second covariant derivatives are local even when global representatives have
different regularity at the omitted pole. -/
theorem cartesian_germ (F G : Space → V) (x : Space) (hg : F =ᶠ[𝓝 x] G) (j : Fin 3) :
    nablaCartesian (fun y => nablaCartesian F y j) x j =
    nablaCartesian (fun y => nablaCartesian G y j) x j := by
  have near : (fun y => nablaCartesian F y j) =ᶠ[𝓝 x] fun y => nablaCartesian G y j := by
    filter_upwards [hg.eventually_nhds] with y hy
    have hy' : F =ᶠ[𝓝 y] G := hy
    simp only [nablaCartesian, hy'.fderiv_eq, hy'.self_of_nhds]
  change fderiv ℝ _ x _ + _ = fderiv ℝ _ x _ + _
  rw [near.fderiv_eq, near.self_of_nhds]

end Input1CapExtension
#print axioms Input1CapExtension.ext_smooth
#print axioms Input1CapExtension.cartesian_germ
