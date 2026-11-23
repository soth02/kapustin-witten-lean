import Input3CoordinateBlock
import SegmentHelpers224
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmActualFiveRows211 Input3RadialCenter
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3CoordinateRows

noncomputable def Kexp : ℝ := 98304*Real.exp (1/8)

theorem absorb (u : ℝ) (hu : 0≤u) :
    (1+u)^4*Real.exp (-u/4)≤Kexp*Real.exp (-u/8) := by
  have H := Real.pow_div_factorial_le_exp ((1+u)/8) (by positivity) 4
  norm_num [Nat.factorial] at H
  have h : (1+u)^4≤98304*Real.exp ((1+u)/8) := by nlinarith only [H]
  apply (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
  dsimp only [Kexp]
  rw [mul_assoc,←Real.exp_add,mul_assoc,←Real.exp_add]
  congr 2
  ring

private theorem transfer {x z r D C A B u v : ℝ} (hx : 0<x) (hz : 0<z) (hr : 0<r)
    (hD : 0<D) (hC : 0<C) (hu : 0≤u) (hv : 0≤v)
    (hA : A≤D*(1+r*x)) (hB : B≤D*x)
    (h2 : u≤C*mass x z r*(r⁻¹)^2) (h1 : v≤C*mass x z r*r⁻¹) :
    A*u+2*B*v ≤ (3*D*C*Kexp)*(z/x)*x*r⁻¹*Real.exp (-(r*x)/8) := by
  have hu0 := mul_pos hr hx
  have ht := div_pos hz hx
  have hm : 0≤mass x z r := by dsimp [mass]; positivity
  have h := add_le_add (mul_le_mul hA h2 hu (by positivity)) (mul_le_mul_of_nonneg_left
    (mul_le_mul hB h1 hv (by positivity)) (by norm_num : (0:ℝ)≤2))
  rw [mul_assoc 2 B v]
  apply h.trans
  have he : x*r⁻¹=(r*x)*(r⁻¹)^2 := by field_simp; ring
  have h' : D*(1+r*x)*(C*mass x z r*(r⁻¹)^2)+
      2*(D*x*(C*mass x z r*r⁻¹)) ≤ 3*D*C*(1+r*x)*mass x z r*(r⁻¹)^2 := by
    have h0 : 0≤D*C*mass x z r*(r⁻¹)^2 := by positivity
    nlinarith only [congrArg (fun q : ℝ => q*(D*C*mass x z r)) he,h0]
  apply h'.trans
  calc
    _ = (3*D*C*(z/x)*x*r⁻¹)*((1+r*x)^4*Real.exp (-(r*x)/4)) := by
      dsimp only [mass]; field_simp; ring
    _ ≤ (3*D*C*(z/x)*x*r⁻¹)*(Kexp*Real.exp (-(r*x)/8)) :=
      mul_le_mul_of_nonneg_left (absorb _ hu0.le) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
theorem rows :
    ∃ C : ℝ, 0<C ∧ ∀ a : ℕ, (a=1 ∨ a=2) → ∀ (y s : ℝ) (β : Bool),
      0<y → y≤4 → 0<s → s≤4 → (if β then 2*s≤y else 2*y≤s) →
      ∀ (ξ : Fin 3 → ℝ) (j : Fin 3), 1<GmActualSegment224.radius ξ → ∀ i : Fin 5,
      let Q := GmActualSegment224.rowCurve a y s β ξ j i
      (∀ p q, ContDiffAt ℝ 6 (fun t => Q t p q) 0) ∧
      N (J 2 Q) ≤ C*(min y s/max y s)*(max y s)*(GmActualSegment224.radius ξ)⁻¹*
        Real.exp (-(GmActualSegment224.radius ξ*max y s)/8) := by
  obtain ⟨C,hC,HC⟩ := Input3CoordinateBlock.block
  let S := ∑ k : Fin 3, N (Jc k)
  let D := 1+N Ac+S
  have hS : 0≤S := Finset.sum_nonneg fun k _ => N_nonneg _
  have hD : 0<D := by dsimp [D]; linarith [N_nonneg Ac]
  have h1D : 1≤D := by dsimp [D]; linarith [N_nonneg Ac]
  refine ⟨3*D*C*Kexp,by dsimp [Kexp]; positivity,?_⟩
  intro a ha y s β hy hy4 hs hs4 hord ξ j hr i Q
  let r := GmActualSegment224.radius ξ
  let x := max y s
  let z := min y s
  let K := GmActualOrderedBlock207.blockCurve a y s β ξ j
  have hr0 : 0<r := lt_trans zero_lt_one hr
  have hx : 0<x := hy.trans_le (le_max_left _ _)
  have hz : 0<z := lt_min hy hs
  have hxy : y≤x := le_max_left _ _
  have ⟨hK,HK⟩ := HC a ha y s β hy hy4 hs hs4 hord ξ j hr
  have h2 : N (J 2 K) ≤ C*mass x z r*(r⁻¹)^2 := HK 2 (by decide) (by decide)
  have h1 : N (J 1 K) ≤ C*mass x z r*r⁻¹ := by simpa only [pow_one] using HK 1 (by decide) (by decide)
  have hb {A B : ℝ} (hA : A≤D*(1+r*x)) (hB : B≤D*x) :=
    transfer hx hz hr0 hD hC (N_nonneg (J 2 K)) (N_nonneg (J 1 K)) hA hB h2 h1
  have hU := mul_nonneg hr0.le hx.le
  have hD' := mul_le_mul_of_nonneg_right h1D hU
  let Z := (3*D*C*Kexp)*(z/x)*x*r⁻¹*Real.exp (-(r*x)/8)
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

end Input3CoordinateRows
