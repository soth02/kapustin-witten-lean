import HolderCenteredMajorantTranslation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWHolderCenteredMajorant
open KWTargetPerturbation MeasureTheory Set Real Filter Metric
open scoped Topology

theorem derivative_integrand_support (epsilon : ℝ) (i : Fin 4) (r c : Fin 8)
    (eta w : Point→ℝ) :
    Function.support (derivativeIntegrand epsilon i r c eta w)⊆Function.support eta := by
  intro z hz
  by_contra hn
  have he : eta z=0 := by simpa only [Function.mem_support,not_not] using hn
  exact hz (by simp [derivativeIntegrand,he])

theorem full_derivative_integral (alpha R epsilon A M : ℝ) (ha : 0<alpha)
    (ha1 : alpha<1) (hR : 0≤R) (hA : 0≤A) (hM : 0≤M)
    (i : Fin 4) (r c : Fin 8) (eta w : Point→ℝ)
    (he : Continuous eta) (hwc : Continuous w)
    (heta : ∀z,|eta z|≤A) (hw : ∀z,|w z|≤M*‖z‖^alpha)
    (hs : Function.support eta⊆ball (0:Point) R) :
    Integrable (derivativeIntegrand epsilon i r c eta w) ∧
    (∫z : Point,‖derivativeIntegrand epsilon i r c eta w z‖)≤
      17*A*M*marginConstant alpha*R^alpha := by
  have h := ball_derivative_integral alpha R epsilon A M ha ha1 hR hA hM i r c eta w he hwc heta hw
  have hsup := (derivative_integrand_support epsilon i r c eta w).trans hs
  have hind : (ball (0:Point) R).indicator (derivativeIntegrand epsilon i r c eta w)=
      derivativeIntegrand epsilon i r c eta w := indicator_eq_self.mpr hsup
  refine ⟨?_,?_⟩
  · have hi := (integrable_indicator_iff measurableSet_ball).mpr h.1
    simpa only [hind] using hi
  · have hnormsup : Function.support (fun z=>‖derivativeIntegrand epsilon i r c eta w z‖)⊆ball (0:Point) R := by
      intro z hz
      exact hsup (by simpa only [Function.mem_support,norm_ne_zero_iff] using hz)
    rw [←integral_indicator measurableSet_ball,indicator_eq_self.mpr hnormsup] at h
    exact h.2

def centeredIntegral (epsilon : ℝ) (i : Fin 4) (r c : Fin 8)
    (eta g : Point→ℝ) (x : Point) : ℝ :=
  ∫z : Point,derivativeIntegrand epsilon i r c eta (centeredSource g x) z

theorem full_centered_integral (alpha R epsilon A M : ℝ) (ha : 0<alpha)
    (ha1 : alpha<1) (hR : 0≤R) (hA : 0≤A) (hM : 0≤M)
    (i : Fin 4) (r c : Fin 8) (eta g : Point→ℝ)
    (he : Continuous eta) (hgc : Continuous g) (heta : ∀z,|eta z|≤A)
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha)
    (hs : Function.support eta⊆ball (0:Point) R) (x : Point) :
    Integrable (derivativeIntegrand epsilon i r c eta (centeredSource g x)) ∧
    (∫z : Point,‖derivativeIntegrand epsilon i r c eta (centeredSource g x) z‖)≤
      17*A*M*marginConstant alpha*R^alpha :=
  full_derivative_integral alpha R epsilon A M ha ha1 hR hA hM i r c eta (centeredSource g x)
    he (centered_source_continuous g hgc x) heta (centered_source_bound alpha M g hg x) hs

theorem centered_integral_difference (alpha R epsilon A M : ℝ) (ha : 0<alpha)
    (ha1 : alpha<1) (hR : 0≤R) (hA : 0≤A) (hM : 0≤M)
    (i : Fin 4) (r c : Fin 8) (eta g : Point→ℝ)
    (he : Continuous eta) (hgc : Continuous g) (heta : ∀z,|eta z|≤A)
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha)
    (hs : Function.support eta⊆ball (0:Point) R) (x x' : Point) :
    |centeredIntegral epsilon i r c eta g x-centeredIntegral epsilon i r c eta g x'|≤
      34*A*M*marginConstant (alpha/2)*R^(alpha/2)*‖x-x'‖^(alpha/2) := by
  have hx := full_centered_integral alpha R epsilon A M ha ha1 hR hA hM i r c eta g he hgc heta hg hs x
  have hx' := full_centered_integral alpha R epsilon A M ha ha1 hR hA hM i r c eta g he hgc heta hg hs x'
  have ht := full_derivative_integral (alpha/2) R epsilon A (2*M*‖x-x'‖^(alpha/2))
    (by positivity) (by linarith) hR hA (by positivity) i r c eta
    (fun z=>centeredSource g x z-centeredSource g x' z) he
    ((centered_source_continuous g hgc x).sub (centered_source_continuous g hgc x')) heta
    (translated_centered_bound alpha M ha hM g hg x x') hs
  unfold centeredIntegral
  rw [←integral_sub hx.1 hx'.1]
  have heq : (fun z=>derivativeIntegrand epsilon i r c eta (centeredSource g x) z-
      derivativeIntegrand epsilon i r c eta (centeredSource g x') z)=
      derivativeIntegrand epsilon i r c eta (fun z=>centeredSource g x z-centeredSource g x' z) := by
    funext z; unfold derivativeIntegrand; ring
  rw [heq]
  calc
    _ ≤ ∫z : Point,‖derivativeIntegrand epsilon i r c eta
        (fun z=>centeredSource g x z-centeredSource g x' z) z‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z : Point=>derivativeIntegrand epsilon i r c eta
          (fun z=>centeredSource g x z-centeredSource g x' z) z)
    _ ≤ 17*A*(2*M*‖x-x'‖^(alpha/2))*marginConstant (alpha/2)*R^(alpha/2) := ht.2
    _ = _ := by ring

theorem centered_integral_continuous (alpha R epsilon A M : ℝ) (ha : 0<alpha)
    (ha1 : alpha<1) (hR : 0≤R) (hA : 0≤A) (hM : 0≤M)
    (i : Fin 4) (r c : Fin 8) (eta g : Point→ℝ)
    (he : Continuous eta) (hgc : Continuous g) (heta : ∀z,|eta z|≤A)
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha)
    (hs : Function.support eta⊆ball (0:Point) R) :
    Continuous (centeredIntegral epsilon i r c eta g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun y : Point=>34*A*M*marginConstant (alpha/2)*R^(alpha/2)*
      ‖y-x‖^(alpha/2)) := continuous_const.mul
    ((continuous_id.sub continuous_const).norm.rpow_const (fun _=>Or.inr (by positivity)))
  have ht : Tendsto (fun y : Point=>34*A*M*marginConstant (alpha/2)*R^(alpha/2)*
      ‖y-x‖^(alpha/2)) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow (by positivity : alpha/2≠0)] using hc.tendsto x
  apply squeeze_zero (fun _=>dist_nonneg) _ ht
  intro y
  simpa only [Real.dist_eq] using centered_integral_difference alpha R epsilon A M ha ha1 hR hA hM
    i r c eta g he hgc heta hg hs y x

end KWHolderCenteredMajorant
