import HolderCenteredMajorantKernel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace KWHolderCenteredMajorant
open KWTargetPerturbation MeasureTheory Set Real Filter Metric

def centeredSource (g : Point→ℝ) (x z : Point) : ℝ := g (x-z)-g x

theorem centered_source_continuous (g : Point→ℝ) (hg : Continuous g) (x : Point) :
    Continuous (centeredSource g x) :=
  (hg.comp (continuous_const.sub continuous_id)).sub continuous_const

theorem centered_source_bound (alpha M : ℝ) (g : Point→ℝ)
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha) (x z : Point) :
    |centeredSource g x z|≤M*‖z‖^alpha := by
  have he : (x-z)-x=-z := by abel
  simpa only [centeredSource,he,norm_neg] using hg (x-z) x

theorem half_power_interpolation (alpha r h : ℝ) (ha : 0<alpha)
    (hr : 0≤r) (hh : 0≤h) :
    min (r^alpha) (h^alpha)≤h^(alpha/2)*r^(alpha/2) := by
  by_cases hr0 : r=0
  · subst r
    simp [Real.zero_rpow ha.ne',Real.zero_rpow (by positivity : alpha/2≠0),
      min_eq_left (Real.rpow_nonneg hh alpha)]
  by_cases hh0 : h=0
  · subst h
    simp [Real.zero_rpow ha.ne',Real.zero_rpow (by positivity : alpha/2≠0),
      min_eq_right (Real.rpow_nonneg hr alpha)]
  have hrp : 0<r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hhp : 0<h := lt_of_le_of_ne hh (Ne.symm hh0)
  have hs (t : ℝ) (ht : 0<t) : t^alpha=t^(alpha/2)*t^(alpha/2) := by
    rw [←Real.rpow_add ht]
    congr 1; ring
  rcases le_total r h with hrh|hhr
  · rw [min_eq_left (Real.rpow_le_rpow hr hrh ha.le),hs r hrp]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr hrh (by positivity))
      (Real.rpow_nonneg hr _)
  · rw [min_eq_right (Real.rpow_le_rpow hh hhr ha.le),hs h hhp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh hhr (by positivity))
      (Real.rpow_nonneg hh _)

theorem translated_centered_bound (alpha M : ℝ) (ha : 0<alpha) (hM : 0≤M)
    (g : Point→ℝ) (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha) (x x' z : Point) :
    |centeredSource g x z-centeredSource g x' z|≤
      (2*M*‖x-x'‖^(alpha/2))*‖z‖^(alpha/2) := by
  have hz : |centeredSource g x z-centeredSource g x' z|≤2*M*‖z‖^alpha := by
    have h1 := centered_source_bound alpha M g hg x z
    have h2 := centered_source_bound alpha M g hg x' z
    have ht := abs_sub (centeredSource g x z) (centeredSource g x' z)
    linarith
  have hx : |centeredSource g x z-centeredSource g x' z|≤2*M*‖x-x'‖^alpha := by
    have he : (x-z)-(x'-z)=x-x' := by abel
    have h1 := hg (x-z) (x'-z)
    rw [he] at h1
    have h2 := hg x x'
    have hid : centeredSource g x z-centeredSource g x' z=
        (g (x-z)-g (x'-z))-(g x-g x') := by unfold centeredSource; ring
    rw [hid]
    have ht := abs_sub (g (x-z)-g (x'-z)) (g x-g x')
    linarith
  have hm : |centeredSource g x z-centeredSource g x' z|≤
      2*M*min (‖z‖^alpha) (‖x-x'‖^alpha) := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0≤2*M)]
    exact le_min hz hx
  calc
    _ ≤ 2*M*min (‖z‖^alpha) (‖x-x'‖^alpha) := hm
    _ ≤ 2*M*(‖x-x'‖^(alpha/2)*‖z‖^(alpha/2)) :=
      mul_le_mul_of_nonneg_left (half_power_interpolation alpha ‖z‖ ‖x-x'‖ ha
        (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

theorem actual_centered_ball_integral (alpha R epsilon A M : ℝ) (ha : 0<alpha)
    (ha1 : alpha<1) (hR : 0≤R) (hA : 0≤A) (hM : 0≤M)
    (i : Fin 4) (r c : Fin 8) (eta g : Point→ℝ)
    (he : Continuous eta) (hgc : Continuous g) (heta : ∀z,|eta z|≤A)
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha) (x : Point) :
    IntegrableOn (derivativeIntegrand epsilon i r c eta (centeredSource g x)) (ball 0 R) ∧
    (∫z in ball (0:Point) R,‖derivativeIntegrand epsilon i r c eta (centeredSource g x) z‖)≤
      17*A*M*marginConstant alpha*R^alpha :=
  ball_derivative_integral alpha R epsilon A M ha ha1 hR hA hM i r c eta
    (centeredSource g x) he (centered_source_continuous g hgc x) heta
    (centered_source_bound alpha M g hg x)

theorem actual_translated_ball_integral (alpha R epsilon A M : ℝ) (ha : 0<alpha)
    (ha1 : alpha<1) (hR : 0≤R) (hA : 0≤A) (hM : 0≤M)
    (i : Fin 4) (r c : Fin 8) (eta g : Point→ℝ)
    (he : Continuous eta) (hgc : Continuous g) (heta : ∀z,|eta z|≤A)
    (hg : ∀x y,|g x-g y|≤M*‖x-y‖^alpha) (x x' : Point) :
    IntegrableOn (derivativeIntegrand epsilon i r c eta
      (fun z=>centeredSource g x z-centeredSource g x' z)) (ball 0 R) ∧
    (∫z in ball (0:Point) R,‖derivativeIntegrand epsilon i r c eta
      (fun z=>centeredSource g x z-centeredSource g x' z) z‖)≤
      34*A*M*marginConstant (alpha/2)*R^(alpha/2)*‖x-x'‖^(alpha/2) := by
  have h := ball_derivative_integral (alpha/2) R epsilon A (2*M*‖x-x'‖^(alpha/2))
    (by positivity) (by linarith) hR hA (by positivity) i r c eta
    (fun z=>centeredSource g x z-centeredSource g x' z) he
    ((centered_source_continuous g hgc x).sub (centered_source_continuous g hgc x')) heta
    (translated_centered_bound alpha M ha hM g hg x x')
  refine ⟨h.1,?_⟩
  convert h.2 using 1; ring

end KWHolderCenteredMajorant

