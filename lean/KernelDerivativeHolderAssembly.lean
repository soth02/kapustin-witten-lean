import KernelDerivativeHolderFar

/-! The full signed derivative combines the centered, exterior and contact
terms. Small distances use the source exponent; large distances use actual
global derivative bounds. No second spatial derivative of the kernel occurs. -/
noncomputable section
set_option autoImplicit false
namespace KWKernelDerivativeHolder
open KWTargetPerturbation KWDiracKernel KWKernelDerivativeFar KWKernelDerivativeBounds
open KWFirstDerivativeAssembly KWKernelDerivativeMean KWHolderCenteredMajorant
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff

theorem bounded_local_holder_global (beta B C : ℝ) (hb : 0 ≤ beta)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (f : Point → ℝ)
    (hf : ∀ x, |f x| ≤ B)
    (hlocal : ∀ x y, ‖x-y‖ ≤ 1 → |f x-f y| ≤ C*‖x-y‖^beta) :
    ∀ x y, |f x-f y| ≤ (C+2*B)*‖x-y‖^beta := by
  intro x y
  by_cases hxy : ‖x-y‖ ≤ 1
  · exact (hlocal x y hxy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · have hp : 1 ≤ ‖x-y‖^beta := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hb
    calc
      _ ≤ |f x|+|f y| := abs_sub _ _
      _ ≤ 2*B := by linarith [hf x, hf y]
      _ ≤ (2*B)*‖x-y‖^beta := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

theorem singularCoordinate_bounds (alpha R delta A M : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hR : 0 ≤ R) (hd : 0 < delta)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (eta g : Point → ℝ) (he : Continuous eta) (hgc : Continuous g)
    (hgs : HasCompactSupport g) (heta : ∀ z, |eta z| ≤ A)
    (hetac : ∀ z, |1-eta z| ≤ A)
    (hp : EqOn eta (fun _ => 1) (ball (0:Point) delta))
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha)
    (hs : Function.support eta ⊆ ball (0:Point) R) (i : Fin 4) (r c : Fin 8) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ x, |singularCoordinate eta g r c i x| ≤ B) ∧
      (∀ x y, |singularCoordinate eta g r c i x - singularCoordinate eta g r c i y| ≤
        C*‖x-y‖^(alpha/2)) := by
  obtain ⟨B₀,hB₀⟩ := hgs.exists_bound_of_continuousOn hgc.continuousOn
  let Bg := max B₀ 0
  have hBg : 0 ≤ Bg := le_max_right _ _
  have hgBound (x : Point) : |g x| ≤ Bg := by
    by_cases hx : g x=0
    · simpa only [hx, abs_zero] using hBg
    · exact (hB₀ x (subset_tsupport g hx)).trans (le_max_left _ _)
  let Bn := 17*A*M*marginConstant alpha*R^alpha
  let Bf := 17*A*delta^(-4:ℝ)*(∫ z, |g z|)
  let Bt := |contactMean eta i r c| * Bg
  let Cn := 34*A*M*marginConstant (alpha/2)*R^(alpha/2)
  let Cf := 34*A*delta^(-4:ℝ)*volume.real (tsupport g)*M
  let Ct := |contactMean eta i r c| * M
  have hBn : 0 ≤ Bn := by dsimp [Bn, marginConstant]; positivity
  have hBf : 0 ≤ Bf := by
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => abs_nonneg _))
  have hBt : 0 ≤ Bt := mul_nonneg (abs_nonneg _) hBg
  have hCn : 0 ≤ Cn := by dsimp [Cn, marginConstant]; positivity
  have hCf : 0 ≤ Cf := by dsimp [Cf]; positivity
  have hCt : 0 ≤ Ct := mul_nonneg (abs_nonneg _) hM
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hgs
  have hcenter (x : Point) : |centeredIntegral 0 i r c eta g x| ≤ Bn := by
    exact (show |centeredIntegral 0 i r c eta g x| ≤
        ∫ z, ‖derivativeIntegrand 0 i r c eta (centeredSource g x) z‖ from by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (derivativeIntegrand 0 i r c eta (centeredSource g x))).trans
      (full_centered_integral alpha R 0 A M ha ha1 hR hA hM i r c eta g he hgc heta hg hs x).2
  have hfar (x : Point) : |farDerivative 0 eta g i r c x| ≤ Bf :=
    far_derivative_bound 0 A delta hA hd eta g he hgc hgi hetac hp i r c x
  have hcontact (x : Point) : |contactMean eta i r c*g x| ≤ Bt := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hgBound x) (abs_nonneg _)
  have hbound (x : Point) : |singularCoordinate eta g r c i x| ≤ Bn+Bf+Bt := by
    exact (abs_add _ _).trans (add_le_add
      ((abs_add _ _).trans (add_le_add (hcenter x) (hfar x))) (hcontact x))
  have hlocal (x y : Point) (hxy : ‖x-y‖ ≤ 1) :
      |singularCoordinate eta g r c i x-singularCoordinate eta g r c i y| ≤
        (Cn+Cf+Ct)*‖x-y‖^(alpha/2) := by
    have hn := centered_integral_difference alpha R 0 A M ha ha1 hR hA hM
      i r c eta g he hgc heta hg hs x y
    have hf := far_derivative_holder 0 alpha A delta M hA hd hM
      eta g he hgc hgs hetac hp hg i r c x y
    have ht := contact_holder alpha M eta g hg i r c x y
    have hpow : ‖x-y‖^alpha ≤ ‖x-y‖^(alpha/2) :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy (by positivity) (by linarith)
    change |(centeredIntegral 0 i r c eta g x+farDerivative 0 eta g i r c x+
      contactMean eta i r c*g x) -
      (centeredIntegral 0 i r c eta g y+farDerivative 0 eta g i r c y+
      contactMean eta i r c*g y)| ≤ _
    rw [show (centeredIntegral 0 i r c eta g x+farDerivative 0 eta g i r c x+
      contactMean eta i r c*g x) -
      (centeredIntegral 0 i r c eta g y+farDerivative 0 eta g i r c y+
      contactMean eta i r c*g y) =
      (centeredIntegral 0 i r c eta g x-centeredIntegral 0 i r c eta g y)+
      (farDerivative 0 eta g i r c x-farDerivative 0 eta g i r c y)+
      (contactMean eta i r c*g x-contactMean eta i r c*g y) from by ring]
    calc
      _ ≤ (|centeredIntegral 0 i r c eta g x-centeredIntegral 0 i r c eta g y|+
          |farDerivative 0 eta g i r c x-farDerivative 0 eta g i r c y|)+
          |contactMean eta i r c*g x-contactMean eta i r c*g y| :=
        (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
      _ ≤ (Cn*‖x-y‖^(alpha/2)+Cf*‖x-y‖^alpha)+Ct*‖x-y‖^alpha :=
        add_le_add (add_le_add hn hf) ht
      _ ≤ (Cn*‖x-y‖^(alpha/2)+Cf*‖x-y‖^(alpha/2))+Ct*‖x-y‖^(alpha/2) :=
        add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hpow hCf) _)
          (mul_le_mul_of_nonneg_left hpow hCt)
      _ = _ := by ring
  refine ⟨Bn+Bf+Bt, Cn+Cf+Ct+2*(Bn+Bf+Bt), by positivity, by positivity,
    hbound, ?_⟩
  exact bounded_local_holder_global (alpha/2) (Bn+Bf+Bt) (Cn+Cf+Ct)
    (by positivity) (by positivity) (by positivity) _ hbound hlocal

theorem singularDerivative_bounds (alpha R delta A M : ℝ)
    (ha : 0 < alpha) (ha1 : alpha < 1) (hR : 0 ≤ R) (hd : 0 < delta)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (eta g : Point → ℝ) (he : Continuous eta) (hgc : Continuous g)
    (hgs : HasCompactSupport g) (heta : ∀ z, |eta z| ≤ A)
    (hetac : ∀ z, |1-eta z| ≤ A)
    (hp : EqOn eta (fun _ => 1) (ball (0:Point) delta))
    (hg : ∀ x y, |g x-g y| ≤ M*‖x-y‖^alpha)
    (hs : Function.support eta ⊆ ball (0:Point) R) (r c : Fin 8) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ x, ‖singularDerivative eta g r c x‖ ≤ B) ∧
      (∀ x y, ‖singularDerivative eta g r c x-singularDerivative eta g r c y‖ ≤
        C*‖x-y‖^(alpha/2)) := by
  classical
  choose Bi Ci hBi hCi hb hc using fun i : Fin 4 =>
    singularCoordinate_bounds alpha R delta A M ha ha1 hR hd hA hM
      eta g he hgc hgs heta hetac hp hg hs i r c
  have hBS : 0 ≤ ∑ i : Fin 4, Bi i := Finset.sum_nonneg (fun i _ => hBi i)
  have hCS : 0 ≤ ∑ i : Fin 4, Ci i := Finset.sum_nonneg (fun i _ => hCi i)
  refine ⟨4*(∑ i : Fin 4, Bi i), 4*(∑ i : Fin 4, Ci i), by positivity, by positivity, ?_, ?_⟩
  · intro x
    apply scalar_linear_norm_four _ _ hBS
    intro i
    rw [singularDerivative, coordinateMap_single]
    exact (hb i x).trans (Finset.single_le_sum (fun j _ => hBi j) (Finset.mem_univ i))
  · intro x y
    have hb' : 0 ≤ (∑ i : Fin 4, Ci i)*‖x-y‖^(alpha/2) := by positivity
    have hh := scalar_linear_norm_four
      (singularDerivative eta g r c x-singularDerivative eta g r c y)
      ((∑ i : Fin 4, Ci i)*‖x-y‖^(alpha/2)) hb' (by
        intro i
        simp only [ContinuousLinearMap.sub_apply, singularDerivative, coordinateMap_single]
        exact (hc i x y).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => hCi j) (Finset.mem_univ i))
          (Real.rpow_nonneg (norm_nonneg _) _)))
    exact hh.trans_eq (by ring)

end KWKernelDerivativeHolder
