import Input2AngularPhysicalMultiplier
import Input2CanonicalAmbientRadial229
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set MeasureTheory Filter KWSzaHtail258 Input2PolarTensorCore946
open scoped Topology ENNReal
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

private theorem squared_difference {a b : K} {f g : Sphere3→CValue}
    (ha : (a:Sphere3→CValue)=ᵐ[σ] f) (hb : (b:Sphere3→CValue)=ᵐ[σ] g) :
    ‖a-b‖^2=∫ n, ‖f n-g n‖^2 ∂σ := by
  rw [Input2CanonicalAmbientRadial229.l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub a b,ha,hb] with n h h1 h2
  simp only [h,Pi.sub_apply,h1,h2]

theorem multiplier_continuous {ε : ℝ} (hε : 0≤ε) (I : Set ℝ) (A : ℝ→Sphere3→FibreOp)
    (v : K) (hN : MemLp (weighted v) 2 σ)
    (hb : ∀ R∈I,∀ n : Sphere3, 0<(n:Euc3) 2 → (n:Euc3) 2*‖A R n‖≤ε)
    (ha : ∀ R∈I, AEStronglyMeasurable (fun n => A R n (v n)) σ)
    (hc : ∀ n : Sphere3, 0<(n:Euc3) 2 → ContinuousOn (fun R => A R n (v n)) I)
    (m : ℝ→K) (rep : ∀ R∈I, (m R:Sphere3→CValue)=ᵐ[σ] fun n => A R n (v n)) :
    ContinuousOn m I := by
  intro s hS
  let F := fun R (n:Sphere3) => ‖A R n (v n)-A s n (v n)‖^2
  let g := fun n => (2*ε)^2*‖weighted v n‖^2
  have hg : Integrable g σ := ((memLp_two_iff_integrable_sq_norm hN.1).mp hN).const_mul _
  have bd (R : ℝ) (hR : R∈I) : ∀ᵐ n ∂σ, ‖F R n‖≤g n := by
    filter_upwards [fibre_bound hε (A R) (hb R hR) v,fibre_bound hε (A s) (hb s hS) v] with n h1 h2
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hε] at h1 h2
    have he := (norm_sub_le (A R n (v n)) (A s n (v n))).trans (add_le_add h1 h2)
    have h' : ‖A R n (v n)-A s n (v n)‖≤(2*ε)*‖weighted v n‖ := he.trans_eq (by ring)
    change ‖_ ^ (2:ℕ)‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _),show g n=((2*ε)*‖weighted v n‖)^2 from (mul_pow ..).symm]
    exact pow_le_pow_left₀ (norm_nonneg _) h' 2
  have hpos : ∀ᵐ (n:Sphere3) ∂σ, 0<(n:Euc3) 2 := ae_restrict_mem (isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜:=ℝ) (2:Fin 3)).continuous.comp continuous_subtype_val)).measurableSet
  have hlim : ∀ᵐ n ∂σ, Tendsto (fun R => F R n) (𝓝[I] s) (𝓝 0) := by
    filter_upwards [hpos] with n hn
    simpa only [F,sub_self,norm_zero,zero_pow (by decide : 2≠0)] using
      (((hc n hn s hS).tendsto.sub_const (A s n (v n))).norm.pow 2)
  have hInt := tendsto_integral_filter_of_dominated_convergence g
    (eventually_mem_nhdsWithin.mono (fun R hR => ((ha R hR).sub (ha s hS)).norm.pow 2))
    (eventually_mem_nhdsWithin.mono bd) hg hlim
  have eq : (fun R => ∫ n,F R n ∂σ)=ᶠ[𝓝[I] s] fun R => ‖m R-m s‖^2 :=
    eventually_mem_nhdsWithin.mono (fun R hR => (squared_difference (rep R hR) (rep s hS)).symm)
  have hsq : Tendsto (fun R => ‖m R-m s‖^2) (𝓝[I] s) (𝓝 0) := by simpa only [integral_zero] using hInt.congr' eq
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq

end Input2AngularGraph
