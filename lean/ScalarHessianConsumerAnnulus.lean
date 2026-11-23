import ScalarHessianConsumerNewton
import ScalarHessianConsumerLocalization
import NewtonKernelThird

/-! Uniform regularized annular bounds, with actual derivatives of a fixed
cutoff. Constants do not depend on the regularization or unknown field. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs MeasureTheory Set Metric Filter
open KWNewtonKernel (newton)
open scoped ContDiff Topology

theorem cutoff_derivatives_zero (chi : Spatial→ℝ) (z : Spatial) (c : ℝ)
    (he : chi =ᶠ[𝓝 z] fun _=>c) :
    (∀i,spatialDeriv chi z i=0) ∧ (∀i j,hessian chi z i j=0) := by
  constructor
  · intro i
    rw [derivative_congr_near chi (fun _=>c) z he i]
    simp [spatialDeriv]
  · intro i j
    rw [hessian_congr_near chi (fun _=>c) z he i j]
    simp [hessian,spatialDeriv]

theorem cutoff_jet_bound (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi) :
    ∃ B : ℝ,0≤B ∧ (∀z i,|spatialDeriv chi z i|≤B) ∧
      (∀z i j,|hessian chi z i j|≤B) := by
  have hG (i : Fin 3) : ∃B:ℝ,0≤B ∧ ∀z,|spatialDeriv chi z i|≤B := by
    obtain ⟨B,hB⟩ := (derivative_smooth chi hc i).continuous.bounded_above_of_compact_support
      (derivative_compact chi hc hcc i)
    exact ⟨B,(norm_nonneg (spatialDeriv chi 0 i)).trans (hB 0),hB⟩
  have hH (i j : Fin 3) : ∃B:ℝ,0≤B ∧ ∀z,|hessian chi z i j|≤B := by
    obtain ⟨B,hB⟩ := (derivative_smooth _ (derivative_smooth chi hc i) j).continuous.bounded_above_of_compact_support
      (derivative_compact _ (derivative_smooth chi hc i) (derivative_compact chi hc hcc i) j)
    exact ⟨B,(norm_nonneg (hessian chi 0 i j)).trans (hB 0),hB⟩
  choose G hG0 hGb using hG
  choose H hH0 hHb using hH
  let B := (∑i:Fin 3,G i)+(∑i:Fin 3,∑j:Fin 3,H i j)
  have hg0 : 0≤∑i:Fin 3,G i := Finset.sum_nonneg (fun i _=>hG0 i)
  have hh0 : 0≤∑i:Fin 3,∑j:Fin 3,H i j :=
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hH0 i j))
  refine ⟨B,add_nonneg hg0 hh0,?_,?_⟩
  · intro z i
    exact (hGb i z).trans ((Finset.single_le_sum (fun k _=>hG0 k) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right hh0))
  · intro z i j
    have hi : H i j≤∑j:Fin 3,H i j :=
      Finset.single_le_sum (fun k _=>hH0 i k) (Finset.mem_univ j)
    have hj : (∑j:Fin 3,H i j)≤∑i:Fin 3,∑j:Fin 3,H i j :=
      Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun j _=>hH0 k j)) (Finset.mem_univ i)
    exact (hHb i j z).trans (hi.trans (hj.trans (le_add_of_nonneg_left hg0)))

def annularN : ℝ := (1/16:ℝ)^(-1:ℝ)
def annularH : ℝ := 4*(1/16:ℝ)^(-3:ℝ)
def annularT : ℝ := 24*(1/16:ℝ)^(-4:ℝ)

theorem annular_kernel_bounds (epsilon : ℝ) (z : Spatial) (hz : (1/16:ℝ)≤‖z‖) :
    |newton epsilon z|≤annularN ∧
    (∀i j,|hessian (newton epsilon) z i j|≤annularH) ∧
    (∀i j k,|spatialDeriv (fun w=>hessian (newton epsilon) w i j) z k|≤annularT) := by
  have hn : z≠0 := by intro he; simp [he] at hz; norm_num at hz
  have hp (a : ℝ) (ha : a≤0) : ‖z‖^a≤(1/16:ℝ)^a :=
    Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) hz ha
  refine ⟨(KWNewtonKernel.newton_bound epsilon z hn).trans (hp (-1) (by norm_num)),?_,?_⟩
  · intro i j
    exact (KWNewtonKernel.actual_hessian_bound epsilon z hn i j).trans
      (mul_le_mul_of_nonneg_left (hp (-3) (by norm_num)) (by norm_num))
  · intro i j k
    exact (KWNewtonKernel.actual_third_bound epsilon z hn i j k).trans
      (mul_le_mul_of_nonneg_left (hp (-4) (by norm_num)) (by norm_num))

theorem cutoff_error_bound (chi : Spatial→ℝ)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (B : ℝ) (hB : 0≤B) (hG : ∀z i,|spatialDeriv chi z i|≤B)
    (hH : ∀z i j,|hessian chi z i j|≤B)
    (epsilon : ℝ) (i j : Fin 3) (z : Spatial) :
    |cutoffError chi (fun w=>hessian (newton epsilon) w i j) z|≤
      6*B*annularT+3*B*annularH := by
  by_cases hz : z∈ball (0:Spatial) (1/16)
  · have he : chi =ᶠ[𝓝 z] fun _=>1 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact ho w hw
    obtain ⟨hg,hh⟩ := cutoff_derivatives_zero chi z 1 he
    simp only [cutoffError,laplacian,hg,hh,zero_mul,add_zero,mul_zero,abs_zero]
    dsimp [annularT,annularH]
    positivity
  · have hz' : (1/16:ℝ)≤‖z‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hz
    obtain ⟨_,hk,ht⟩ := annular_kernel_bounds epsilon z hz'
    have hmul (k : Fin 3) : |spatialDeriv chi z k*
        spatialDeriv (fun w=>hessian (newton epsilon) w i j) z k|≤B*annularT := by
      rw [abs_mul]
      exact mul_le_mul (hG z k) (ht i j k) (abs_nonneg _) hB
    have hl : |laplacian chi z|≤3*B := by
      unfold laplacian
      exact ((abs_add _ _).trans (add_le_add (abs_add _ _) (le_refl _))).trans
        (by linarith [hH z 0 0,hH z 1 1,hH z 2 2])
    have hp : |laplacian chi z*hessian (newton epsilon) z i j|≤3*B*annularH := by
      rw [abs_mul]
      exact mul_le_mul hl (hk i j) (abs_nonneg _) (by positivity)
    unfold cutoffError
    have hs : |spatialDeriv chi z 0*spatialDeriv (fun w=>hessian (newton epsilon) w i j) z 0+
        spatialDeriv chi z 1*spatialDeriv (fun w=>hessian (newton epsilon) w i j) z 1+
        spatialDeriv chi z 2*spatialDeriv (fun w=>hessian (newton epsilon) w i j) z 2|≤3*(B*annularT) :=
      ((abs_add _ _).trans (add_le_add (abs_add _ _) (le_refl _))).trans
        (by linarith [hmul 0,hmul 1,hmul 2])
    calc
      _ ≤ |2*(_+_+_)|+|laplacian chi z*hessian (newton epsilon) z i j| := abs_add _ _
      _ ≤ 2*(3*(B*annularT))+3*B*annularH := by
        rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
        exact add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) hp
      _ = _ := by ring

end KWScalarHessianConsumer
