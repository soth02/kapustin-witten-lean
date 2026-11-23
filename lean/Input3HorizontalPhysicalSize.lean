import Input3HorizontalSynthesis
import Input3VerticalNearSize

open scoped BigOperators
open KWTargetPerturbation Input3PhysicalKernel Input3HorizontalKernel Input3ComparableSymbol Input3Shell
set_option autoImplicit false
noncomputable section
namespace Input3NearKernelSize

theorem physical_entries (i : Fin 5) (p q : Point) (h : Guard p q) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ k l, ‖realRow i (disp p q) (p 3) (q 3) k l‖ ≤ B) :
    ‖physical i p q‖ ≤ 576*B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [← KWXprimeU0.norm_flat (physical i p q u),flat_action _ _ _ h]
  refine (Input3SourceBand.flat_bound _ _ (fun _ _ => B) he (le_of_eq (KWXprimeU0.norm_flat u))).trans_eq ?_
  simp; ring

theorem weight_eq (i : Fin 5) {y r : ℝ} (hy : 0<y) (hr : 0<r) :
    y^(-3:ℝ)*(r/y)^(-nu i) = factor i y r⁻¹*r⁻¹^3 := by
  rw [Real.rpow_neg hy.le,show y^(3:ℝ) = y^3 from Real.rpow_natCast y 3]
  by_cases h : i=0
  · rw [show nu i=3 by simp [nu,h],Real.rpow_neg (div_nonneg hr.le hy.le),
      show (r/y)^(3:ℝ) = (r/y)^3 from Real.rpow_natCast (r/y) 3,factor,if_pos h]
    field_simp [div_pow,hr.ne',hy.ne']
  · rw [show nu i=4 by simp [nu,h],Real.rpow_neg (div_nonneg hr.le hy.le),
      show (r/y)^(4:ℝ) = (r/y)^4 from Real.rpow_natCast (r/y) 4,factor,if_neg h]
    field_simp [div_pow,hr.ne',hy.ne']; ring

theorem horizontal : ∃ A : ℝ, 0<A ∧ ∀ (i : Fin 5) (p q : Point),
    p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → p 3≠q 3 → 0<rT p q → rT p q ≤ p 3/2 →
    2*|p 3-q 3| ≤ rT p q → ‖physical i p q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu i) := by
  obtain ⟨C,hC,H⟩ := synth_at_scale
  let A := 576*C*132*66^3
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro i p q hp hq hne hr hnear hh
  obtain ⟨j,hj⟩ := Input3WrappedFourier.horizontal_phase hr hh
  let r := rT p q
  let y := p 3
  let s := q 3
  let M := max y s
  have hy : 0<y := hp.1
  have hs : 0<s := hq.1
  have hr0 : 0<r := hr
  change 2*|y-s| ≤ r at hh
  change r ≤ y/2 at hnear
  have hr2 : r ≤ 2 := by linarith [hp.2]
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have hMy : M ≤ 2*y := max_le (by linarith) (by linarith [(abs_le.mp (show |y-s| ≤ r/2 by linarith)).1])
  have hcomp : M ≤ 2*min y s := by
    have h := abs_le.mp (show |y-s| ≤ r/2 by linarith)
    rcases le_total y s with hys|hsy
    · simp only [M,max_eq_right hys,min_eq_left hys]; linarith [h.1]
    · simp only [M,max_eq_left hsy,min_eq_right hsy]; linarith [h.2]
  let L := ⌈64/r⌉₊
  have hlow : 64/r ≤ (L:ℝ) := Nat.le_ceil _
  have hupp := Nat.ceil_lt_add_one (by positivity : 0 ≤ 64/r)
  have hLr : 64 ≤ (L:ℝ)*r := (div_le_iff₀ hr0).mp hlow
  have hrL : (L:ℝ)*r ≤ 66 := by
    change (L:ℝ) < 64/r+1 at hupp
    exact (mul_lt_mul_of_pos_right hupp hr0).le.trans (by rw [add_mul,div_mul_cancel₀ _ hr0.ne',one_mul]; linarith)
  have h32 : 32 ≤ L := by
    have h : (32:ℝ) ≤ (L:ℝ) := le_trans ((le_div_iff₀ hr0).mpr (by linarith)) hlow
    exact_mod_cast h
  have hLp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hscale : 2 ≤ M*(L:ℝ) := by
    have hmr : r ≤ M := le_trans (by linarith : r ≤ y) (le_max_left ..)
    nlinarith only [mul_le_mul_of_nonneg_left hmr hLp.le,hLr]
  have hph : (L:ℝ)⁻¹ ≤ ‖GmOffDiagOverlap159.dj j (disp p q)‖ := by
    apply le_trans _ hj
    rw [← one_div]
    apply (div_le_iff₀ hLp).mpr
    change 1 ≤ r/6*L
    nlinarith only [hLr]
  have hfac : 0 ≤ factor i M L := by unfold factor; split <;> positivity
  have hentry (k l : Fin 24) : ‖realRow i (disp p q) y s k l‖ ≤ C*factor i M L*(L:ℝ)^3 :=
    (Complex.abs_re_le_norm _).trans (H L h32 j i y s hp.1 hp.2 hq.1 hq.2 hne hcomp hscale _ hph k l)
  have hkernel := physical_entries i p q ⟨hp,hq,hr.ne'⟩ (by positivity) hentry
  have hLu : (L:ℝ) ≤ 66*r⁻¹ := (le_div_iff₀ hr0).mpr hrL
  have hFt : 0 ≤ factor i y r⁻¹ := by unfold factor; split <;> positivity
  have hFle : factor i M L ≤ 132*factor i y r⁻¹ := by
    unfold factor
    split
    · norm_num
    · have e := mul_le_mul hMy hLu hLp.le (by linarith : 0≤2*y)
      nlinarith only [e]
  change ‖physical i p q‖ ≤ A*y^(-3:ℝ)*(r/y)^(-nu i)
  rw [mul_assoc,weight_eq _ hy hr0]
  calc
    _ ≤ 576*(C*factor i M L*(L:ℝ)^3) := hkernel
    _ ≤ 576*(C*(132*factor i y r⁻¹)*(66*r⁻¹)^3) := by gcongr
    _ = _ := by dsimp [A]; ring

end Input3NearKernelSize
