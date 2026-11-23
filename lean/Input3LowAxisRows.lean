import Input3LowBlock
import SegmentHelpers224
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmActualFiveRows211
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3LowAxisRows

private theorem transfer {x r D C A B u v : ℝ} (hx : 0<x) (hr : 0<r)
    (hD : 0<D) (hC : 0<C) (hsm : r*x≤1) (hu : 0≤u) (hv : 0≤v)
    (hA : A≤D*(1+r*x)) (hB : B≤D*x)
    (h2 : u≤C*(r*x)*(r⁻¹)^2) (h1 : v≤C*(r*x)*r⁻¹) :
    A*u+2*B*v ≤ (4*D*C)*x*r⁻¹ := by
  have ha : A≤2*D := by nlinarith only [hA,mul_le_mul_of_nonneg_left hsm hD.le]
  have hu' : u≤C*x*r⁻¹ := h2.trans_eq (by field_simp; ring)
  have hv' : v≤C*r⁻¹ := h1.trans (by nlinarith only [mul_le_mul_of_nonneg_right hsm (show 0≤C*r⁻¹ by positivity)])
  have h := mul_le_mul ha hu' hu (by positivity : 0≤2*D)
  have k := mul_le_mul hB hv' hv (by positivity : 0≤D*x)
  nlinarith only [h,k]

theorem rows :
    ∃ C : ℝ, 0<C ∧ ∀ a : ℕ, (a=1 ∨ a=2) → ∀ (y s : ℝ) (β : Bool),
      0<y → y≤4 → 0<s → s≤4 → (if β then s≤y else y≤s) →
      ∀ (ξ : Fin 3 → ℝ) (j : Fin 3), 1<GmActualSegment224.radius ξ → GmActualSegment224.radius ξ*max y s≤1 → ∀ i : Fin 5,
      let Q := GmActualSegment224.rowCurve a y s β ξ j i
      (∀ p q, ContDiffAt ℝ 6 (fun t => Q t p q) 0) ∧
      N (J 2 Q) ≤ C*(max y s)*(GmActualSegment224.radius ξ)⁻¹ := by
  obtain ⟨C,hC,HC⟩ := Input3LowBlock.block
  let S := ∑ k : Fin 3, N (Jc k)
  let D := 1+N Ac+S
  have hS : 0≤S := Finset.sum_nonneg fun k _ => N_nonneg _
  have hD : 0<D := by dsimp [D]; linarith [N_nonneg Ac]
  have h1D : 1≤D := by dsimp [D]; linarith [N_nonneg Ac]
  refine ⟨4*D*C,by positivity,?_⟩
  intro a ha y s β hy hy4 hs hs4 hord ξ j hr hsmall i Q
  let r := GmActualSegment224.radius ξ
  let x := max y s
  let K := GmActualOrderedBlock207.blockCurve a y s β ξ j
  have hr0 : 0<r := lt_trans zero_lt_one hr
  have hx : 0<x := hy.trans_le (le_max_left _ _)
  have hxy : y≤x := le_max_left _ _
  have ⟨hK,HK⟩ := HC a ha y s β hy hy4 hs hs4 hord ξ j hr hsmall
  have h2 : N (J 2 K) ≤ C*(r*x)*(r⁻¹)^2 := HK 2 (by decide) (by decide)
  have h1 : N (J 1 K) ≤ C*(r*x)*r⁻¹ := by simpa only [pow_one] using HK 1 (by decide) (by decide)
  have hb {A B : ℝ} (hA : A≤D*(1+r*x)) (hB : B≤D*x) :=
    transfer hx hr0 hD hC hsmall (N_nonneg (J 2 K)) (N_nonneg (J 1 K)) hA hB h2 h1
  have hU := mul_nonneg hr0.le hx.le
  have hD' := mul_le_mul_of_nonneg_right h1D hU
  let Z := (4*D*C)*x*r⁻¹
  have ht (k : Fin 3) :
      let T := fun t : ℝ => (Complex.I*((y*(ξ k+if k=j then t else 0):ℝ):ℂ)) • K t
      (∀ p q, ContDiffAt ℝ 6 (fun t => T t p q) 0) ∧ N (J 2 T)≤Z := by
    intro T
    let A := Complex.I*((y*ξ k:ℝ):ℂ)
    let B := Complex.I*((y*(if k=j then 1 else 0):ℝ):ℂ)
    have he : T=fun t : ℝ => (A+(t:ℂ)*B) • K t := by
      funext t; dsimp only [T,A,B]; congr 1; split_ifs <;> push_cast <;> ring
    rw [he]
    refine ⟨scalar_row_smooth A B K hK,(scalar_row_norm A B K hK 2 (by decide) (by decide)).trans ?_⟩
    norm_num only [Nat.cast_ofNat,Nat.reduceSub]
    apply hb
    · simp only [A,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hy]
      have h := mul_le_mul hxy (GmActualOrderedBlock207.coordinate_bound ξ k) (abs_nonneg _) hx.le
      change y*|ξ k|≤x*r at h
      nlinarith only [h,hD',hD]
    · simp only [B,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hy]
      split_ifs <;> norm_num <;> nlinarith [mul_le_mul_of_nonneg_right h1D hx.le]
  have hn :
      let T := fun t : ℝ => (Ac+(y:ℂ) • hCurve ξ j t)*K t
      (∀ p q, ContDiffAt ℝ 6 (fun t => T t p q) 0) ∧ N (J 2 T)≤Z := by
    intro T
    let A := Ac+(y:ℂ) • hCurve ξ j 0
    let B := (y:ℂ) • ((-Complex.I) • Jc j)
    have he : T=fun t : ℝ => (A+(t:ℂ) • B)*K t := by
      funext t
      change (Ac+(y:ℂ) • hCurve ξ j t)*K t=(A+(t:ℂ) • B)*K t
      rw [hCurve_affine ξ j t]; dsimp only [A,B]; congr 1
      simp only [smul_add,smul_smul,add_assoc]; congr 2; ring
    rw [he]
    refine ⟨affine_row_smooth A B K hK,(ordered_affine_norm A B K hK 2 (by decide) (by decide)).trans ?_⟩
    norm_num only [Nat.cast_ofNat,Nat.reduceSub]
    apply hb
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
  have hzero : N (J 2 K)≤Z := by
    have h := hb (A:=1) (B:=0) (by nlinarith only [h1D,mul_nonneg hD.le hU]) (by positivity)
    simpa using h
  fin_cases i
  · exact ⟨hK,hzero⟩
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact hn

end Input3LowAxisRows
