import Input1Case1Current
import ScalarSphereIBP016
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
set_option autoImplicit false
open MeasureTheory Filter KWKerRealSourceBindCore717 Input1StepACutoff Input1Case1Current
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace
noncomputable section
namespace Input1Case1Divergence

def ambientDiv (J : Space → Space) (x : Space) : ℝ :=
  ∑ j : Fin 3, fderiv ℝ (fun y => J y j) x (sigma j)

private def T (p : Sphere) (j : Fin 3) := sigma j - p.val j • p.val

private theorem cut_smooth (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (e : ℝ) (he : 0 < e)
    (hz : ∀ t ≤ e, a t = 0) (F : Space → ℝ)
    (hf : ContDiffOn ℝ ∞ F {x : Space | 0 < x 2}) :
    ContDiff ℝ ∞ (fun x : Space => a (x 2) * F x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hp : 0 < x 2
  · exact ((ha.comp (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff).contDiffAt).mul
      (hf.contDiffAt ((isOpen_lt continuous_const
        (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hp))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hnear : ∀ᶠ y : Space in 𝓝 x, y 2 < e :=
      (isOpen_lt (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous continuous_const).mem_nhds
        (lt_of_le_of_lt (le_of_not_gt hp) he)
    filter_upwards [hnear] with y hy
    simp [hz _ hy.le]

private theorem sphere_residual (F : Space → ℝ) (hF : ContDiff ℝ 1 F)
    (e : ℝ) (he : 0 < e) (hz : ∀ x : Space, x 2 < e → F x = 0) (j : Fin 3) :
    Integrable (fun p : Sphere => fderiv ℝ F p.val (T p j) - 2 * p.val j * F p.val) area ∧
    (∫ p : Sphere, fderiv ℝ F p.val (T p j) - 2 * p.val j * F p.val ∂area) = 0 := by
  obtain ⟨ha,hb,hab⟩ := Input1ScalarSphereIBP016.scalar_sphere_ibp F j hF
  change Integrable (fun p : Sphere => fderiv ℝ F p.val (T p j)) roundArea at ha
  change Integrable (fun p : Sphere => p.val j * F p.val) roundArea at hb
  change (∫ p : Sphere, fderiv ℝ F p.val (T p j) ∂roundArea) =
    2 * ∫ p : Sphere, p.val j * F p.val ∂roundArea at hab
  simp only [mul_assoc]
  refine ⟨(ha.sub (hb.const_mul 2)).restrict, ?_⟩
  rw [show area = roundArea.restrict upper from rfl, setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_sub ha (hb.const_mul 2), integral_const_mul, hab, sub_self]
  intro p hp
  have hlt : p.val 2 < e := lt_of_le_of_lt (le_of_not_gt hp) he
  have hnear : ∀ᶠ y : Space in 𝓝 p.val, y 2 < e := (isOpen_lt (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous
    continuous_const).mem_nhds hlt
  have germ : F =ᶠ[𝓝 p.val] fun _ => 0 := hnear.mono (fun y hy => hz y hy)
  simp [germ.fderiv_eq, hz _ hlt]

private theorem radial_deriv (lambda : ℝ) (J : Space → Space) (x : Space)
    (hJ : DifferentiableAt ℝ J x)
    (hom : ∀ c : ℝ, 0 < c → J (c • x) = c ^ (-2*lambda) • J x) (j : Fin 3) :
    fderiv ℝ (fun y => J y j) x x = (-2*lambda) * J x j := by
  have hg : DifferentiableAt ℝ (fun y => J y j) x :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt.comp x hJ
  have hray : HasDerivAt (fun c : ℝ => c • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hl := (show HasFDerivAt (fun y => J y j) (fderiv ℝ (fun y => J y j) x) ((1:ℝ) • x) by
    simpa using hg.hasFDerivAt).comp_hasDerivAt 1 hray
  have hr : HasDerivAt (fun c : ℝ => c ^ (-2*lambda) * J x j) ((-2*lambda) * J x j) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := -2*lambda) (Or.inl one_ne_zero)).mul_const (J x j)
  have hnear : (fun c : ℝ => J (c • x) j) =ᶠ[𝓝 1] fun c => c ^ (-2*lambda) * J x j := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with c hc
    rw [hom c hc]; rfl
  exact hl.deriv.symm.trans (hnear.deriv_eq.trans hr.deriv)

private theorem product_deriv (e : ℝ) (p : Sphere) (j : Fin 3) (F : Space → ℝ)
    (hF : DifferentiableAt ℝ F p.val) :
    fderiv ℝ (fun x : Space => chi e (x 2) * F x) p.val (T p j) =
      chi e (tau p) * fderiv ℝ F p.val (T p j) + deriv (chi e) (tau p) *
        ((if j = 2 then 1 else 0) - p.val j * tau p) * F p.val := by
  have hc : HasFDerivAt (fun y : Space => y 2) (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ) p.val :=
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt
  have hchi := ((chi_smooth e).differentiable (by simp) (tau p)).hasDerivAt.comp_hasFDerivAt p.val hc
  have hd := (hchi.mul hF.hasFDerivAt).fderiv
  change fderiv ℝ (fun x : Space => (chi e ∘ fun y : Space => y 2) x * F x) p.val (T p j) = _
  rw [hd]
  have hT : T p j 2 = (if j = 2 then 1 else 0) - p.val j * tau p := by
    simp [T, tau, sigma, EuclideanSpace.single_apply, eq_comm]
  have hpr : (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ) (T p j) = _ := hT
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Function.comp_apply, hpr, tau]
  ring

private theorem current_radial (u v : ℂ) (p : Sphere) :
    radial p u v = ∑ j : Fin 3, p.val j * current u v j := by
  simp [radial, PiLp.inner_apply, mul_comm]

theorem compact_test (lambda : ℝ) (u v : Space → ℂ)
    (hs : ContDiffOn ℝ ∞ (fun x => current (u x) (v x)) {x : Space | 0 < x 2})
    (hom : ∀ c : ℝ, 0 < c → ∀ x : Space, 0 < x 2 →
      current (u (c • x)) (v (c • x)) = c ^ (-2*lambda) • current (u x) (v x))
    (hdiv : ∀ p : Sphere, 0 < tau p →
      ambientDiv (fun x => current (u x) (v x)) p.val =
        2 * weight (tau p) * mass (u p.val) (v p.val)) (e : ℝ) (he : 0 < e) :
    (∫ p : Sphere, chi e (tau p) * bulk lambda p (u p.val) (v p.val) ∂area) =
      -(1/2 : ℝ) * ∫ p : Sphere, deriv (chi e) (tau p) * normal p (u p.val) (v p.val) ∂area := by
  let J (x : Space) := current (u x) (v x)
  let F (j : Fin 3) (x : Space) := chi e (x 2) * J x j
  let R (j : Fin 3) (p : Sphere) := fderiv ℝ (F j) p.val (T p j) - 2 * p.val j * F j p.val
  let M (p : Sphere) := deriv (chi e) (tau p) * normal p (u p.val) (v p.val)
  have sj (j : Fin 3) : ContDiffOn ℝ ∞ (fun x => J x j) {x : Space | 0 < x 2} :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hs
  have ibp (j : Fin 3) : Integrable (R j) area ∧ (∫ p, R j p ∂area) = 0 :=
    sphere_residual (F j) ((cut_smooth _ (chi_smooth e) _ he (fun _ => chi_zero he) _ (sj j)).of_le (by simp))
      e he (fun x hx => by simp [F, chi_zero he hx.le]) j
  have iR : Integrable (fun p => ∑ j : Fin 3, R j p) area :=
    integrable_finset_sum _ (fun j _ => (ibp j).1)
  have iz : (∫ p, ∑ j : Fin 3, R j p ∂area) = 0 := by
    rw [integral_finset_sum _ (fun j _ => (ibp j).1)]
    simp only [fun j => (ibp j).2, Finset.sum_const_zero]
  have hj2 (j : Fin 3) : Continuous (fun p : Sphere => deriv (chi e) (tau p) * J p.val j) :=
    ((cut_smooth _ (contDiff_infty_iff_deriv.mp (chi_smooth e)).2 (e/2) (half_pos he)
      (fun t ht => chi_deriv_off he (fun h => by linarith [h.1])) _ (sj j)).continuous).comp continuous_subtype_val
  have iM : Integrable M area := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    have hc := (hj2 2).sub (continuous_tau.mul (continuous_finset_sum Finset.univ
      (fun j _ => (continuous_coordinate j).mul (hj2 j))))
    apply hc.congr
    intro p
    dsimp only [M, normal]
    rw [current_radial]
    simp only [Fin.sum_univ_three, J]
    ring
  have eqn : (fun p : Sphere => chi e (tau p) * bulk lambda p (u p.val) (v p.val)) =ᵐ[area]
      (fun p => (1/2 : ℝ) * ((∑ j : Fin 3, R j p) - M p)) := by
    filter_upwards [show ∀ᵐ p ∂area, p ∈ upper from ae_restrict_mem upper_open.measurableSet] with p hp
    have ho : ContDiffAt ℝ ∞ J p.val := hs.contDiffAt ((isOpen_lt continuous_const
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous).mem_nhds hp)
    have rd := radial_deriv lambda J p.val (ho.differentiableAt (by simp)) (fun c hc => hom c hc p.val hp)
    have onej (j : Fin 3) : R j p =
        chi e (tau p) * (fderiv ℝ (fun y => J y j) p.val (sigma j) -
          p.val j * ((-2*lambda) * J p.val j)) +
        deriv (chi e) (tau p) * ((if j = 2 then 1 else 0) - p.val j * tau p) * J p.val j -
        2 * p.val j * (chi e (tau p) * J p.val j) := by
      dsimp only [R,F]
      rw [product_deriv e p j (fun y => J y j)
        ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt.comp p.val (ho.differentiableAt (by simp)))]
      simp only [T, map_sub, map_smul, smul_eq_mul, rd]
      rfl
    have hd := hdiv p hp
    change (∑ j : Fin 3, fderiv ℝ (fun y => J y j) p.val (sigma j)) = _ at hd
    simp only [M, bulk, normal, current_radial, onej, Fin.sum_univ_three] at hd ⊢
    change _ = (1/2 : ℝ) * (_ - deriv (chi e) (tau p) * (J p.val 2 -
      tau p * (p.val 0 * J p.val 0 + p.val 1 * J p.val 1 + p.val 2 * J p.val 2)))
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      if_false, if_true]
    dsimp only [J] at hd ⊢
    linear_combination -(chi e (tau p)/2) * hd
  rw [integral_congr_ae eqn, integral_const_mul, integral_sub iR iM, iz]
  ring

end Input1Case1Divergence
#print axioms Input1Case1Divergence.compact_test
