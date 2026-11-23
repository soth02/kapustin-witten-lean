import Input3RemoteAffineJets
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmActualFiveRows211 GmActualSegment224
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

noncomputable def rowCenter (i : Fin 5) (Z : M24) : M24 := if i=0 then Z else if i=4 then Ac*Z else 0

theorem rows_six : ∃ C : ℝ, 0<C ∧ ∀ a : ℕ, (a=1 ∨ a=2) → ∀ (y s : ℝ) (β : Bool),
    0<y → y≤4 → 0<s → s≤4 → (if β then s≤y else y≤s) →
    ∀ (ξ : Fin 3→ℝ) (j : Fin 3), 1≤radius ξ → ∀ i : Fin 5,
    RowJet (radius ξ) (C*(y*radius ξ)) (fun t => rowCurve a y s β ξ j i t-rowCenter i (blockCenter a y s β)) := by
  obtain ⟨C,hC,H⟩ := block_six
  let S := ∑ k : Fin 3, N (Jc k)
  let D := 1+N Ac+N (1:M24)+S
  have hS : 0≤S := Finset.sum_nonneg fun k _ => N_nonneg _
  have hD : 0<D := by dsimp [D];linarith [N_nonneg Ac,N_nonneg (1:M24)]
  have d1 : N (1:M24) ≤D := by dsimp [D];linarith [N_nonneg Ac]
  have dA : N Ac ≤D := by dsimp [D];linarith [N_nonneg (1:M24)]
  have dS : S≤D := by dsimp [D];linarith [N_nonneg Ac,N_nonneg (1:M24)]
  refine ⟨14*D*C,by positivity,?_⟩
  intro a ha y s β hy hy4 hs hs4 ho ξ j hr i
  let r := radius ξ
  let z := min y s
  let K := GmActualOrderedBlock207.blockCurve a y s β ξ j
  let Z := blockCenter a y s β
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  have hz : 0<z := lt_min hy hs
  have HU : RowJet r C K := by simpa only [Bool.false_eq_true,if_false,sub_zero,mul_one] using H a ha y s β hy hy4 hs hs4 ho ξ j hr false
  have HV : RowJet r (C*(z*r)) (fun t => K t-Z) := H a ha y s β hy hy4 hs hs4 ho ξ j hr true
  let W := 14*D*C*(y*r)
  have use (U A B : M24) (hU : N U≤D) (hA : N A≤D*y*r) (hB : N B≤D*y) :
      RowJet r W (fun t => (U+A+(t:ℂ) • B)*K t-U*Z) :=
    shifted_affine hr hy hz (min_le_left ..) hC hD K Z U A B HU HV hU hA hB
  have h0 : N (0:M24)=0 := by simp [N]
  have base : RowJet r W (fun t => K t-Z) := by
    simpa only [add_zero,smul_zero,one_mul] using use 1 0 0 d1 (by rw [h0];positivity) (by rw [h0];positivity)
  have tang (k : Fin 3) :
      RowJet r W (fun t : ℝ => (Complex.I*((y*(ξ k+if k=j then t else 0):ℝ):ℂ)) • K t) := by
    let e : ℝ := if k=j then 1 else 0
    let v := Complex.I*((y*ξ k:ℝ):ℂ)
    let w := Complex.I*((y*e:ℝ):ℂ)
    have hA : N (v • (1:M24)) ≤D*y*r := by
      rw [N_smul]
      simp only [v,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hy]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (GmActualOrderedBlock207.coordinate_bound ξ k) hy.le) d1 (N_nonneg _) (mul_nonneg hy.le hr0.le)
      change y*|ξ k| *N (1:M24)≤y*r*D at h
      linarith only [h]
    have hB : N (w • (1:M24)) ≤D*y := by
      rw [N_smul]
      simp only [w,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hy]
      dsimp only [e];split_ifs <;> simp <;> nlinarith only [mul_le_mul_of_nonneg_right d1 hy.le,mul_nonneg hD.le hy.le]
    have J := use 0 (v • 1) (w • 1) (by rw [h0];exact hD.le) hA hB
    have eq (t : ℝ) : Complex.I*((y*(ξ k+if k=j then t else 0):ℝ):ℂ) = v+(t:ℂ)*w := by
      dsimp only [v,w,e];split_ifs <;> push_cast <;> ring
    simpa only [eq,zero_add,zero_mul,sub_zero,smul_smul,←add_smul,Matrix.smul_mul,one_mul] using J
  have normal : RowJet r W (fun t => (Ac+(y:ℂ) • hCurve ξ j t)*K t-Ac*Z) := by
    let A := (y:ℂ) • hCurve ξ j 0
    let B := (y:ℂ) • ((-Complex.I) • Jc j)
    have hA : N A≤D*y*r := by
      simp only [A,N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
      have hh : N (hCurve ξ j 0)≤r*S := hCurve_bound ξ j
      nlinarith only [mul_le_mul_of_nonneg_left hh hy.le,mul_le_mul_of_nonneg_right dS (mul_nonneg hy.le hr0.le)]
    have hB : N B≤D*y := by
      simp only [B,N_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,norm_neg,Complex.norm_I,one_mul]
      have hh : N (Jc j)≤S := Jc_bound j
      nlinarith only [mul_le_mul_of_nonneg_right (hh.trans dS) hy.le]
    have eq (t : ℝ) : Ac+(y:ℂ) • hCurve ξ j t=Ac+A+(t:ℂ) • B := by
      rw [hCurve_affine ξ j t];dsimp only [A,B];simp only [smul_add,smul_smul,add_assoc];congr 2;ring
    simpa only [eq] using use Ac A B dA hA hB
  fin_cases i
  · exact base
  · change RowJet r W (fun t : ℝ => (Complex.I*((y*(ξ 0+if (0:Fin 3)=j then t else 0):ℝ):ℂ)) • K t - (0:M24))
    simpa only [sub_zero] using tang 0
  · change RowJet r W (fun t : ℝ => (Complex.I*((y*(ξ 1+if (1:Fin 3)=j then t else 0):ℝ):ℂ)) • K t - (0:M24))
    simpa only [sub_zero] using tang 1
  · change RowJet r W (fun t : ℝ => (Complex.I*((y*(ξ 2+if (2:Fin 3)=j then t else 0):ℝ):ℂ)) • K t - (0:M24))
    simpa only [sub_zero] using tang 2
  · exact normal

end Input3RemoteFloor
