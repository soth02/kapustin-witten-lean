import Input1ProjectedHardy
import Input1StepACutoff
import Input1StepAEnergy
set_option autoImplicit false
open MeasureTheory Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547
open Input1StepACutoff Input1ProjectedHardy
open scoped Topology ContDiff
namespace Input1StepALimitApplication

/-- Local differential equation of the projected field, tested on arbitrary
Core representatives agreeing on a neighborhood of the sphere point. -/
def LocalSphereEquation (lambda : ℝ) (G : Space → V) : Prop :=
  ∀ (u : Core) (D : Fin 3 → Core), (∀ j p, (D j).val p = nablaS u p j) →
    ∀ p : Sphere, 0 < tau p → (u.val =ᶠ[𝓝 p] fun x : Sphere => G x.val) →
      ∑ j : Fin 3, nablaS (D j) p j =
        -(∑ k : Fin 3, diagonalAd (modelHiggs p.val k)
          (diagonalAd (modelHiggs p.val k) (G p.val))) - (lambda * (lambda-1)) • G p.val

/-- A cutoff at e/4 is identically one on a full neighborhood of any point at
height at least e. It supplies the Core required by the actual energy identity. -/
theorem cutoff_estimate (lambda : ℝ) (G : Space → V)
    (hG : ContDiffOn ℝ ∞ G {x : Space | 0 < x 2}) (hlocal : LocalSphereEquation lambda G)
    (e : ℝ) (he : 0 < e) :
    (2-lambda*(lambda-1)) * (∫ p : Sphere, ‖chi e (tau p) • G p.val‖ ^ 2 ∂area) ≤
      ∫ p : Sphere, error (chi e) (fun x : Sphere => G x.val) p ∂area := by
  have hsmall : 0 < e/4 := by linarith
  obtain ⟨u, hu, _⟩ := Input1CutCore072.cut_core G hG (chi (e/4)) (chi_smooth _)
    (e/4) hsmall (fun _ h => chi_zero hsmall h)
  have near (p : Sphere) (hp : e ≤ tau p) :
      u.val =ᶠ[𝓝 p] fun x : Sphere => G x.val := by
    have hb : 2*(e/4) < tau p := by linarith
    have hood : ∀ᶠ x in 𝓝 p, 2*(e/4) < tau x := continuous_tau.continuousAt (Ioi_mem_nhds hb)
    filter_upwards [hood] with x hx
    rw [hu]
    change chi (e/4) (tau x) • G x.val = G x.val
    rw [chi_one hsmall hx.le, one_smul]
  have agree (p : Sphere) (hp : e ≤ tau p) : u.val p = G p.val := (near p hp).self_of_nhds
  have localEq (D : Fin 3 → Core) (hD : ∀ j p, (D j).val p = nablaS u p j) :
      Input1StepAEnergy.localEquation u D (chi e) lambda := by
    intro p hp hχ
    have htp : e ≤ tau p := le_of_not_gt (fun hh => hχ (chi_zero he hh.le))
    rw [agree p htp]
    exact hlocal u D hD p hp (near p htp)
  obtain ⟨eta, hval, _, _, henergy⟩ := Input1StepAEnergy.cutEnergy u (chi e)
    (chi_smooth _) e he (fun _ h => chi_zero he h) lambda localEq
  have mass : mass2 eta = ∫ p : Sphere, ‖chi e (tau p) • G p.val‖^2 ∂area := by
    unfold mass2
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    change ‖eta.val p‖ ^ 2 = _
    rw [hval]
    by_cases hp : e ≤ tau p
    · rw [agree p hp]
    · simp [chi_zero he (le_of_not_ge hp)]
  have bound : (∫ p, Input1StepAEnergy.collarError (chi e) u p ∂area) =
      ∫ p : Sphere, error (chi e) (fun x : Sphere => G x.val) p ∂area := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro p
    by_cases hp : e ≤ tau p
    · simp only [Input1StepAEnergy.collarError, error, coefficient, agree p hp]
    · have hz := chi_deriv_off (t := tau p) he (fun h => hp h.1)
      simp [Input1StepAEnergy.collarError, error, coefficient, hz]
  rwa [mass, bound] at henergy

theorem vanish_projected_trace (lambda : ℝ) (hl : (1/2 : ℝ) ≤ lambda)
    (hu : lambda ≤ (3/2 : ℝ)) (z : SourceHS735) (f0 : Sphere → V)
    (hf : MemLp f0 2 area) (hclass : hf.toLp f0 = sourceInclusion735 z)
    (H : E → V) (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2})
    (hlocal : LocalSphereEquation lambda (projectedCone lambda H)) :
    ∀ p ∈ upper, projectedCone lambda H p.val = 0 := by
  let g := fun p : Sphere => projectedCone lambda H p.val
  have hc : ContinuousOn g upper := (smooth lambda H hs).continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ hp => hp)
  obtain ⟨hm,hw⟩ := integrable_trace lambda z f0 hf hclass H hae hs
  obtain ⟨C, _, herror⟩ := uniform_integral_error
  apply Input1CollarLimit.vanish_of_cutoff_estimate lambda C hl hu g hc hm hw chi
    (fun e _ => (chi_smooth e).continuous.measurable)
    (fun e _ t => ⟨chi_nonneg e t, chi_le_one e t⟩) (fun _ he _ ht => chi_one he ht)
  intro e he
  exact (cutoff_estimate lambda _ (smooth lambda H hs) hlocal e he).trans (herror e he g hw)

end Input1StepALimitApplication
#print axioms Input1StepALimitApplication.vanish_projected_trace
