import Input3PeriodicSlabHolder
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open Set
open Input3OriginalProjectors (Label)
open Input3FiniteChart (Space)
open MWLitSpModeContract784 (modeKernel xi)
set_option autoImplicit false
noncomputable section
namespace Input3PositiveApprox

def angle (n : Label) (r : Space) : ℝ := ∑ j,xi n j*r j
def wave (n : Label) (r : Space) : ℝ := Real.cos (angle n r)
noncomputable def polys : Submodule ℝ (Space → ℝ) := Submodule.span ℝ (Set.range wave)

theorem wave_mem (n : Label) : wave n∈polys := Submodule.subset_span (mem_range_self n)

theorem angle_add (n m : Label) (r : Space) : angle (n+m) r = angle n r+angle m r := by
  simp [angle,xi,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
theorem angle_sub (n m : Label) (r : Space) : angle (n-m) r = angle n r-angle m r := by
  simp [angle,xi,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem wave_mul (n m : Label) : wave n*wave m∈polys := by
  have h : wave n*wave m = (1/2:ℝ) • (wave (n-m)+wave (n+m)) := by
    funext r
    simp only [Pi.mul_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,wave,angle_add,angle_sub,Real.cos_add,Real.cos_sub]
    ring
  rw [h]
  exact polys.smul_mem _ (polys.add_mem (wave_mem _) (wave_mem _))

theorem polys_mul {f g : Space → ℝ} (hf : f∈polys) (hg : g∈polys) : f*g∈polys := by
  have hbase (n : Label) : ∀ g∈polys, wave n*g∈polys := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem a ha => obtain ⟨m,rfl⟩ := ha; exact wave_mul n m
    | zero => simpa only [mul_zero] using polys.zero_mem
    | add a b _ _ ha hb => simpa only [mul_add] using polys.add_mem ha hb
    | smul c a _ ha => simpa only [mul_smul_comm] using polys.smul_mem c ha
  induction hf using Submodule.span_induction with
  | mem a ha => obtain ⟨n,rfl⟩ := ha; exact hbase n g hg
  | zero => simpa only [zero_mul] using polys.zero_mem
  | add a b _ _ ha hb => simpa only [add_mul] using polys.add_mem ha hb
  | smul c a _ ha => simpa only [smul_mul_assoc] using polys.smul_mem c ha

theorem polys_one : (1 : Space → ℝ)∈polys := by
  have h : wave 0=1 := by funext r; simp [wave,angle,xi]
  exact h ▸ wave_mem 0

theorem polys_pow {f : Space → ℝ} (hf : f∈polys) (n : ℕ) : f^n∈polys := by
  induction n with
  | zero => simpa only [pow_zero] using polys_one
  | succ n ih => simpa only [pow_succ] using polys_mul ih hf

def scale (n : Label) : ℝ := if n=0 then 1 else 1/2

theorem wave_kernel (n : Label) (r : Space) : wave n r=scale n*modeKernel n r := by
  by_cases hn : n=0
  · subst n; simp [wave,angle,xi,modeKernel,scale]
  · simp only [wave,angle,modeKernel,scale,if_neg hn]; ring

theorem expansion {k : Space → ℝ} (hk : k∈polys) :
    ∃ S : Finset Label, ∃ c : Label → ℝ, ∀ r, k r=∑ n∈S, c n*modeKernel n r := by
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hk
  refine ⟨a.support,fun n => a n*scale n,fun r => ?_⟩
  have h := congrFun ha r
  change (∑ n∈a.support, a n • wave n) r = k r at h
  rw [←h,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Pi.smul_apply,smul_eq_mul,wave_kernel,mul_assoc]

end Input3PositiveApprox
