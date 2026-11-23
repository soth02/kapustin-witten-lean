import Input3ComparableBlock
import SegmentHelpers224
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmActualFiveRows211
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3ComparableRows

private theorem scalar_bound (r C E L : ℝ) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hE : 0 ≤ E) (hL : 0 ≤ L) (A B : ℂ) (K : ℝ → Mat)
    (hK : ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun t : ℝ => K t p q) 0)
    (hjets : ∀ m : ℕ, m ≤ 6 → N (J m K) ≤ C * (r⁻¹)^m * E)
    (hA : ‖A‖ ≤ L*r) (hB : ‖B‖ ≤ L) (m : ℕ) (hm : m ≤ 6) :
    N (J m (fun t => (A + (t : ℂ)*B) • K t)) ≤
      (7*L*C) * (r * (r⁻¹)^m) * E := by
  have hr0 : 0 < r := by linarith
  have hp : 0 ≤ (r⁻¹)^m := pow_nonneg (inv_nonneg.mpr hr0.le) _
  by_cases hm0 : m = 0
  · subst m
    rw [jet_zero]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, pow_zero, mul_one]
    have hk0 := hjets 0 (by omega)
    rw [jet_zero] at hk0
    simp only [pow_zero, mul_one] at hk0
    have hb := (le_of_eq (N_smul A (K 0))).trans
      (mul_le_mul hA hk0 (N_nonneg _) (by positivity : 0 ≤ L*r))
    nlinarith [mul_nonneg hL (mul_nonneg hC hE),
      mul_nonneg hr0.le (mul_nonneg hL (mul_nonneg hC hE))]
  · have hm1 : 1 ≤ m := by omega
    have hpred := hjets (m-1) (by omega)
    rw [predecessor_power r hr0 m hm1] at hpred
    have hx := scalar_row_norm A B K hK m hm1 hm
    have ha := mul_le_mul hA (hjets m hm) (N_nonneg _) (by positivity : 0 ≤ L*r)
    have hb := mul_le_mul hB hpred (N_nonneg _) hL
    have hmc : (m : ℝ) ≤ 6 := by exact_mod_cast hm
    have hb' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    have hn : 0 ≤ L * (C * (r * (r⁻¹)^m) * E) := by positivity
    have hlast := mul_le_mul_of_nonneg_right hmc hn
    nlinarith [ha, hb', hlast]
theorem rows :
    ∃ C : ℝ, 0<C ∧ ∀ a : ℕ, (a=1 ∨ a=2) → ∀ (y s : ℝ) (β : Bool),
      0<y → y≤4 → 0<s → s≤4 → (if β then s≤y else y≤s) → max y s≤2*min y s →
      ∀ (ξ : Fin 3 → ℝ) (j : Fin 3), 1≤GmActualSegment224.radius ξ → 1≤max y s*GmActualSegment224.radius ξ → ∀ i : Fin 5,
      let Q := GmActualSegment224.rowCurve a y s β ξ j i
      (∀ p q, ContDiffAt ℝ 6 (fun t => Q t p q) 0) ∧
      ∀ m : ℕ, m≤6 → N (J m Q) ≤ C*(max y s)*(GmActualSegment224.radius ξ*((GmActualSegment224.radius ξ)⁻¹)^m)*
        Real.exp (-(|y-s| *GmActualSegment224.radius ξ)/2) := by
  obtain ⟨C,hC,HC⟩ := Input3ComparableBlock.block
  let S := ∑ k : Fin 3, N (Jc k)
  let D := 1+N Ac+S
  have hS : 0≤S := Finset.sum_nonneg fun k _ => N_nonneg _
  have hD : 0<D := by dsimp [D]; linarith [N_nonneg Ac]
  have h1D : 1≤D := by dsimp [D]; linarith [N_nonneg Ac]
  refine ⟨14*D*C,by positivity,?_⟩
  intro a ha y s β hy hy4 hs hs4 hord hcomp ξ j hr hscale i Q
  let r := GmActualSegment224.radius ξ
  let x := max y s
  let K := GmActualOrderedBlock207.blockCurve a y s β ξ j
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  have hx : 0<x := hy.trans_le (le_max_left _ _)
  have hxy : y≤x := le_max_left _ _
  have ⟨hK,HK⟩ := HC a ha y s β hy hy4 hs hs4 hord hcomp ξ j hr hscale
  let E := Real.exp (-(|y-s| *r)/2)
  let L := 2*D*x
  have hL : 0<L := by dsimp only [L]; positivity
  have hE : 0<E := Real.exp_pos _
  have hKj (m : ℕ) (hm : m≤6) : N (J m K)≤C*(r⁻¹)^m*E := (HK m hm).trans_eq (by change C*((r⁻¹)^m*E)=C*(r⁻¹)^m*E; ring)
  have hU := mul_nonneg hr0.le hx.le
  have hD' := mul_le_mul_of_nonneg_right h1D hU
  have hb {A B : ℝ} (hA : A≤D*(1+r*x)) (hB : B≤D*x) : A≤L*r ∧ B≤L := by
    change 1≤x*r at hscale
    dsimp only [L]
    constructor
    · nlinarith only [hA,mul_le_mul_of_nonneg_left hscale hD.le]
    · nlinarith only [hB,mul_pos hD hx]
  let Z := fun m : ℕ => (14*D*C)*x*(r*(r⁻¹)^m)*E
  have hZ (m : ℕ) : (7*L*C)*(r*(r⁻¹)^m)*E=Z m := by dsimp only [L,Z]; ring
  have ht (k : Fin 3) :
      let T := fun t : ℝ => (Complex.I*((y*(ξ k+if k=j then t else 0):ℝ):ℂ)) • K t
      (∀ p q, ContDiffAt ℝ 6 (fun t => T t p q) 0) ∧ ∀ m : ℕ, m≤6 → N (J m T)≤Z m := by
    intro T
    let A := Complex.I*((y*ξ k:ℝ):ℂ)
    let B := Complex.I*((y*(if k=j then 1 else 0):ℝ):ℂ)
    have he : T=fun t : ℝ => (A+(t:ℂ)*B) • K t := by
      funext t; dsimp only [T,A,B]; congr 1; split_ifs <;> push_cast <;> ring
    rw [he]
    refine ⟨scalar_row_smooth A B K hK,?_⟩
    intro m hm
    rw [←hZ]
    apply scalar_bound r C E L hr hC.le hE.le hL.le A B K hK hKj _ _ m hm
    all_goals first | apply (fun ha => (hb (B:=0) ha (by positivity)).1) | apply (fun ha => (hb (A:=0) (by positivity) ha).2)
    · simp only [A,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hy]
      have h := mul_le_mul hxy (GmActualOrderedBlock207.coordinate_bound ξ k) (abs_nonneg _) hx.le
      change y*|ξ k|≤x*r at h
      nlinarith only [h,hD',hD]
    · simp only [B,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hy]
      split_ifs <;> norm_num <;> nlinarith [mul_le_mul_of_nonneg_right h1D hx.le]
  have hn :
      let T := fun t : ℝ => (Ac+(y:ℂ) • hCurve ξ j t)*K t
      (∀ p q, ContDiffAt ℝ 6 (fun t => T t p q) 0) ∧ ∀ m : ℕ, m≤6 → N (J m T)≤Z m := by
    intro T
    let A := Ac+(y:ℂ) • hCurve ξ j 0
    let B := (y:ℂ) • ((-Complex.I) • Jc j)
    have he : T=fun t : ℝ => (A+(t:ℂ) • B)*K t := by
      funext t
      change (Ac+(y:ℂ) • hCurve ξ j t)*K t=(A+(t:ℂ) • B)*K t
      rw [hCurve_affine ξ j t]; dsimp only [A,B]; congr 1
      simp only [smul_add,smul_smul,add_assoc]; congr 2; ring
    rw [he]
    refine ⟨affine_row_smooth A B K hK,?_⟩
    intro m hm
    rw [←hZ]
    apply affine_row_bound r C E L hr hC.le hE.le hL.le A B K hK hKj _ _ m hm
    all_goals first | apply (fun ha => (hb (B:=0) ha (by positivity)).1) | apply (fun ha => (hb (A:=0) (by positivity) ha).2)
    · apply (N_add _ _).trans
      rw [N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
      have h := mul_le_mul hxy (hCurve_bound ξ j) (N_nonneg _) hx.le
      change y*N (hCurve ξ j 0)≤x*(r*S) at h
      dsimp only [D]
      nlinarith only [h,hS,hU,mul_nonneg (N_nonneg Ac) hU]
    · simp only [B,N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,norm_neg,Complex.norm_I,one_mul]
      have h := mul_le_mul hxy (Jc_bound j) (N_nonneg _) hx.le
      change y*N (Jc j)≤x*S at h
      dsimp only [D]
      nlinarith only [h,hx,mul_nonneg (N_nonneg Ac) hx.le]
  have hzero (m : ℕ) (hm : m≤6) : N (J m K)≤Z m := by
    refine (hKj m hm).trans ?_
    have hscale' : 1≤x*r := hscale
    have hfac : 1≤14*D*x*r := by nlinarith only [hscale',mul_le_mul_of_nonneg_right h1D (mul_nonneg hx.le hr0.le)]
    have ht := mul_le_mul_of_nonneg_right hfac (show 0≤C*(r⁻¹)^m*E by positivity)
    dsimp only [Z]
    linarith only [ht]
  fin_cases i
  · exact ⟨hK,hzero⟩
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact hn

end Input3ComparableRows
