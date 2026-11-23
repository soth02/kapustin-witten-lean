import Input3HorizontalGradientSynthesis
import Input3HorizontalPhysicalSize
import Input3SlopeWeights

open KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3NearSlope
open GmOffDiagOverlap159 Input3SeparatedKernel Input3ComparableSymbol
set_option autoImplicit false
noncomputable section
namespace Input3GradientSynthesis

theorem physical_entry : ∃ A : ℝ, 0<A ∧ ∀ (i : Fin 5) (k : Fin 3) (p q : Point),
    p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → p 3≠q 3 → 0<rT p q → rT p q ≤ p 3/2 →
    2*|p 3-q 3| ≤ rT p q → ∀ a b : Fin 24,
    ‖F216 (fun n => v k n*Input3SeparatedKernel.coeff i (p 3) (q 3) n a b) (disp p q)‖ ≤ A*slopeWeight i (p 3) (rT p q) := by
  obtain ⟨C,hC,H⟩ := gradient_at_scale
  let A := C*132*66^4
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro i k p q hp hq hne hr hnear hh a b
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
  have hLu : (L:ℝ) ≤ 66*r⁻¹ := (le_div_iff₀ hr0).mpr hrL
  have hFt : 0 ≤ factor i y r⁻¹ := by unfold factor; split <;> positivity
  have hFle : factor i M L ≤ 132*factor i y r⁻¹ := by
    unfold factor
    split
    · norm_num
    · have e := mul_le_mul hMy hLu hLp.le (by linarith : 0≤2*y)
      nlinarith only [e]
  have hk := H L h32 j k i y s hp.1 hp.2 hq.1 hq.2 hne hcomp hscale _ hph a b
  have eq : factor i y r⁻¹*r⁻¹^4 = slopeWeight i y r := by
    unfold factor slopeWeight; split <;> ring
  calc
    _ ≤ C*factor i M L*(L:ℝ)^4 := hk
    _ ≤ C*(132*factor i y r⁻¹)*(66*r⁻¹)^4 := by gcongr
    _ = A*(factor i y r⁻¹*r⁻¹^4) := by dsimp [A]; ring
    _ = _ := by rw [eq]

end Input3GradientSynthesis
