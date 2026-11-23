import LocalizedWeakSourceLp
import ActualWeakForce
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Bounded Hölder algebra with an explicit exponent for finite derivative jets.
This predicate is only an abbreviation for displayed global inequalities. -/
set_option autoImplicit false
noncomputable section
namespace KWFiniteHolderJets
open KWTargetPerturbation Set Filter
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {alpha : ℝ}

def BoundedHolder (alpha : ℝ) (f : Point → E) : Prop :=
  ∃ A M : ℝ, 0≤A ∧ 0≤M ∧ (∀x,‖f x‖≤A) ∧
    ∀x y,‖f x-f y‖≤M*‖x-y‖^alpha

omit [NormedSpace ℝ E] in
theorem bounded_holder_continuous (ha : 0<alpha) (f : Point → E) (hf : BoundedHolder alpha f) :
    Continuous f := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun y : Point => M*‖y-x‖^alpha) := continuous_const.mul
    ((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr ha.le))
  have ht : Tendsto (fun y : Point => M*‖y-x‖^alpha) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using hc.tendsto x
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro y
  simpa only [dist_eq_norm] using hh y x

omit [NormedSpace ℝ E] in
theorem bounded_holder_const (e : E) : BoundedHolder alpha (fun _ : Point => e) := by
  refine ⟨‖e‖,0,norm_nonneg _,le_rfl,fun _ => le_rfl,?_⟩
  intro x y
  simp

omit [NormedSpace ℝ E] in
theorem bounded_holder_add (f g : Point → E)
    (hf : BoundedHolder alpha f) (hg : BoundedHolder alpha g) :
    BoundedHolder alpha (fun x => f x+g x) := by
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
theorem bounded_holder_neg (f : Point → E) (hf : BoundedHolder alpha f) :
    BoundedHolder alpha (fun x => -f x) := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  refine ⟨A,M,hA,hM,?_,?_⟩
  · simpa only [norm_neg] using hb
  · intro x y
    simpa only [neg_sub_neg,norm_sub_rev] using hh x y

theorem bounded_holder_clm (L : E →L[ℝ] F) (f : Point → E)
    (hf : BoundedHolder alpha f) : BoundedHolder alpha (fun x => L (f x)) := by
  obtain ⟨A,M,hA,hM,hb,hh⟩ := hf
  refine ⟨‖L‖*A,‖L‖*M,by positivity,by positivity,?_,?_⟩
  · intro x
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  · intro x y
    rw [←map_sub,mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh x y) (norm_nonneg _))

theorem bounded_holder_apply (f : Point → E →L[ℝ] F) (g : Point → E)
    (hf : BoundedHolder alpha f) (hg : BoundedHolder alpha g) :
    BoundedHolder alpha (fun x => f x (g x)) := by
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
      _ ≤ A*(N*‖x-y‖^alpha)+(M*‖x-y‖^alpha)*B :=
        add_le_add (mul_le_mul (hb x) (hk x y) (norm_nonneg _) hA)
          (mul_le_mul (hh x y) (hc y) (norm_nonneg _) (by positivity))
      _ = _ := by ring

theorem bounded_holder_smul (f : Point → ℝ) (g : Point → E)
    (hf : BoundedHolder alpha f) (hg : BoundedHolder alpha g) :
    BoundedHolder alpha (fun x => f x • g x) := by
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
      _ ≤ A*(N*‖x-y‖^alpha)+(M*‖x-y‖^alpha)*B :=
        add_le_add (mul_le_mul (hb x) (hk x y) (norm_nonneg _) hA)
          (mul_le_mul (hh x y) (hc y) (norm_nonneg _) (by positivity))
      _ = _ := by ring

omit [NormedSpace ℝ E] in
theorem bounded_holder_sum {I : Type*} (s : Finset I) (f : I → Point → E)
    (hf : ∀i∈s,BoundedHolder alpha (f i)) :
    BoundedHolder alpha (fun x => ∑i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_holder_const (0:E)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using bounded_holder_add (f i)
      (fun x => ∑j∈s,f j x) (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem bounded_holder_smooth (ha : 0≤alpha) (ha1 : alpha≤1) (f : Point → E)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : BoundedHolder alpha f := by
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by simp)
  have hB0 : 0≤B := (norm_nonneg (f 0)).trans (hB 0)
  refine ⟨B,(L:ℝ)+2*B,hB0,by positivity,hB,?_⟩
  intro x y
  by_cases hs : ‖x-y‖≤1
  · have hp : ‖x-y‖≤‖x-y‖^alpha :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) hs ha1
    calc
      _ ≤ (L:ℝ)*‖x-y‖ := by simpa only [dist_eq_norm] using hL.dist_le_mul x y
      _ ≤ (L:ℝ)*‖x-y‖^alpha := mul_le_mul_of_nonneg_left hp L.coe_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hp : (1:ℝ)≤‖x-y‖^alpha := Real.one_le_rpow (not_le.mp hs).le ha
    calc
      _ ≤ ‖f x‖+‖f y‖ := norm_sub_le _ _
      _ ≤ 2*B := by linarith [hB x,hB y]
      _ ≤ (2*B)*‖x-y‖^alpha := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [L.coe_nonneg]) (by positivity)

end KWFiniteHolderJets
