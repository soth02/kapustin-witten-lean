import LocalizedWeakSourceLp
import ActualWeakForce
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Elementary bounded half-Hölder algebra for the literal KW source.
This predicate is only an abbreviation for displayed global inequalities. -/
set_option autoImplicit false
noncomputable section
namespace KWCompactHolderSource
open KWTargetPerturbation Set Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def BoundedHalfHolder (f : Point → E) : Prop :=
  ∃ A M : ℝ, 0≤A ∧ 0≤M ∧ (∀x,‖f x‖≤A) ∧
    ∀x y,‖f x-f y‖≤M*‖x-y‖^(1/2:ℝ)

omit [NormedSpace ℝ E] in
theorem bounded_half_holder_continuous (f : Point → E) (hf : BoundedHalfHolder f) :
    Continuous f := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun y : Point => M*‖y-x‖^(1/2:ℝ)) := continuous_const.mul
    ((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr (by norm_num)))
  have ht : Tendsto (fun y : Point => M*‖y-x‖^(1/2:ℝ)) (𝓝 x) (𝓝 0) := by
    simpa using hc.tendsto x
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro y
  simpa only [dist_eq_norm] using hh y x

omit [NormedSpace ℝ E] in
theorem bounded_half_holder_const (e : E) : BoundedHalfHolder (fun _ : Point => e) := by
  refine ⟨‖e‖,0,norm_nonneg _,le_rfl,fun _ => le_rfl,?_⟩
  intro x y
  simp

omit [NormedSpace ℝ E] in
theorem bounded_half_holder_add (f g : Point → E)
    (hf : BoundedHalfHolder f) (hg : BoundedHalfHolder g) :
    BoundedHalfHolder (fun x => f x+g x) := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  obtain ⟨B,N,hB,hN,hc,hk⟩ := hg
  refine ⟨A+B,M+N,by positivity,by positivity,?_,?_⟩
  · intro x
    exact (norm_add_le _ _).trans (add_le_add (hb x) (hc x))
  · intro x y
    have he : (f x+g x)-(f y+g y)=(f x-f y)+(g x-g y) := by abel
    rw [he,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hh x y) (hk x y))

omit [NormedSpace ℝ E] in
theorem bounded_half_holder_neg (f : Point → E) (hf : BoundedHalfHolder f) :
    BoundedHalfHolder (fun x => -f x) := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  refine ⟨A,M,hA,hM,?_,?_⟩
  · simpa only [norm_neg] using hb
  · intro x y
    simpa only [neg_sub_neg,norm_sub_rev] using hh x y

theorem bounded_half_holder_clm (L : E →L[ℝ] F) (f : Point → E)
    (hf : BoundedHalfHolder f) : BoundedHalfHolder (fun x => L (f x)) := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  refine ⟨‖L‖*A,‖L‖*M,by positivity,by positivity,?_,?_⟩
  · intro x
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · intro x y
    rw [←map_sub,mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh x y) (norm_nonneg _))

theorem bounded_half_holder_apply (f : Point → E →L[ℝ] F) (g : Point → E)
    (hf : BoundedHalfHolder f) (hg : BoundedHalfHolder g) :
    BoundedHalfHolder (fun x => f x (g x)) := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  obtain ⟨B,N,hB,hN,hc,hk⟩ := hg
  refine ⟨A*B,A*N+M*B,by positivity,by positivity,?_,?_⟩
  · intro x
    exact ((f x).le_opNorm _).trans (mul_le_mul (hb x) (hc x) (norm_nonneg _) hA)
  · intro x y
    have he : f x (g x)-f y (g y)=f x (g x-g y)+(f x-f y) (g y) := by
      simp only [map_sub,ContinuousLinearMap.sub_apply]
      abel
    rw [he]
    calc
      _ ≤ ‖f x‖*‖g x-g y‖+‖f x-f y‖*‖g y‖ :=
        (norm_add_le _ _).trans (add_le_add ((f x).le_opNorm _) ((f x-f y).le_opNorm _))
      _ ≤ A*(N*‖x-y‖^(1/2:ℝ))+(M*‖x-y‖^(1/2:ℝ))*B :=
        add_le_add (mul_le_mul (hb x) (hk x y) (norm_nonneg _) hA)
          (mul_le_mul (hh x y) (hc y) (norm_nonneg _) (by positivity))
      _ = _ := by ring

theorem bounded_half_holder_smul (f : Point → ℝ) (g : Point → E)
    (hf : BoundedHalfHolder f) (hg : BoundedHalfHolder g) :
    BoundedHalfHolder (fun x => f x • g x) := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  obtain ⟨B,N,hB,hN,hc,hk⟩ := hg
  refine ⟨A*B,A*N+M*B,by positivity,by positivity,?_,?_⟩
  · intro x
    rw [norm_smul]
    exact mul_le_mul (hb x) (hc x) (norm_nonneg _) hA
  · intro x y
    have he : f x • g x-f y • g y=f x • (g x-g y)+(f x-f y) • g y := by
      simp only [smul_sub,sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖f x‖*‖g x-g y‖+‖f x-f y‖*‖g y‖ := by
        simpa only [norm_smul] using norm_add_le (f x • (g x-g y)) ((f x-f y) • g y)
      _ ≤ A*(N*‖x-y‖^(1/2:ℝ))+(M*‖x-y‖^(1/2:ℝ))*B :=
        add_le_add (mul_le_mul (hb x) (hk x y) (norm_nonneg _) hA)
          (mul_le_mul (hh x y) (hc y) (norm_nonneg _) (by positivity))
      _ = _ := by ring

omit [NormedSpace ℝ E] in
theorem bounded_half_holder_sum {I : Type*} (s : Finset I) (f : I → Point → E)
    (hf : ∀i∈s,BoundedHalfHolder (f i)) :
    BoundedHalfHolder (fun x => ∑i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_half_holder_const (0:E)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using bounded_half_holder_add (f i)
      (fun x => ∑j∈s,f j x) (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem bounded_half_holder_smooth (f : Point → E)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : BoundedHalfHolder f := by
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  have hB0 : 0≤B := (norm_nonneg (f 0)).trans (hB 0)
  refine ⟨B,(L:ℝ)+2*B,hB0,by positivity,hB,?_⟩
  intro x y
  by_cases hs : ‖x-y‖≤1
  · have hp : ‖x-y‖≤‖x-y‖^(1/2:ℝ) :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) hs (by norm_num)
    calc
      _ ≤ (L:ℝ)*‖x-y‖ := by simpa only [dist_eq_norm] using hL.dist_le_mul x y
      _ ≤ (L:ℝ)*‖x-y‖^(1/2:ℝ) := mul_le_mul_of_nonneg_left hp L.coe_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hp : (1:ℝ)≤‖x-y‖^(1/2:ℝ) := Real.one_le_rpow (not_le.mp hs).le (by norm_num)
    calc
      _ ≤ ‖f x‖+‖f y‖ := norm_sub_le _ _
      _ ≤ 2*B := by linarith [hB x,hB y]
      _ ≤ (2*B)*‖x-y‖^(1/2:ℝ) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [L.coe_nonneg]) (by positivity)

end KWCompactHolderSource
