import Input3LowAxisRows
import Input3ComparableRows
open GmActualSegment224 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3ComparableSecond

theorem rows : ∃ C : ℝ, 0<C ∧ ∀ a : ℕ, (a=1 ∨ a=2) → ∀ (y s : ℝ) (β : Bool),
    0<y → y≤4 → 0<s → s≤4 → (if β then s≤y else y≤s) → max y s≤2*min y s →
    ∀ (ξ : Fin 3 → ℝ) (j : Fin 3), 1<radius ξ → ∀ i : Fin 5,
    let Q := rowCurve a y s β ξ j i
    (∀ p q, ContDiffAt ℝ 6 (fun t => Q t p q) 0) ∧
    N (J 2 Q)≤C*(max y s)*(radius ξ)⁻¹*Real.exp (-(|y-s| *radius ξ)/2) := by
  obtain ⟨A,hA,H⟩ := Input3LowAxisRows.rows
  obtain ⟨B,hB,K⟩ := Input3ComparableRows.rows
  let C := A*Real.exp 1+B
  have hAE := mul_pos hA (Real.exp_pos 1)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a ha y s β hy hy4 hs hs4 hβ hc ξ j hr i Q
  let M := max y s
  let r := radius ξ
  let d := |y-s|
  have hm : 0<M := hy.trans_le (le_max_left ..)
  have hr0 : 0<r := lt_trans zero_lt_one hr
  have hd : d≤M := by
    change |y-s|≤max y s
    exact abs_le.mpr ⟨by linarith [le_max_right y s],by linarith [le_max_left y s]⟩
  by_cases hsmall : r*M≤1
  · have H0 := H a ha y s β hy hy4 hs hs4 hβ ξ j hr hsmall i
    refine ⟨H0.1,H0.2.trans ?_⟩
    have he : 1≤Real.exp 1*Real.exp (-(d*r)/2) := by
      rw [←Real.exp_add,Real.one_le_exp_iff]
      nlinarith only [hsmall,mul_le_mul_of_nonneg_right hd hr0.le]
    change A*M*r⁻¹≤C*M*r⁻¹*Real.exp (-(d*r)/2)
    dsimp only [C]
    nlinarith only [mul_le_mul_of_nonneg_right he (show 0≤A*M*r⁻¹ by positivity),
      show 0≤B*M*r⁻¹*Real.exp (-(d*r)/2) by positivity]
  · have hbig : 1≤M*r := by linarith only [le_of_not_ge hsmall,mul_comm M r]
    have hh := K a ha y s β hy hy4 hs hs4 hβ hc ξ j hr.le hbig i
    refine ⟨hh.1,(hh.2 2 (by decide)).trans ?_⟩
    change B*M*(r*(r⁻¹)^2)*Real.exp (-(d*r)/2)≤C*M*r⁻¹*Real.exp (-(d*r)/2)
    rw [show r*(r⁻¹)^2=r⁻¹ by field_simp; ring]
    have hCB : B≤C := by dsimp only [C]; linarith
    gcongr

end Input3ComparableSecond
