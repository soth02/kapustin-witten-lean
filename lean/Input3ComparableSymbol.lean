import Input3ComparableRows
import GmLatticeSampleBinding244
import Input3SeparatedKernel
open GmOffDiagSym159 GmActualSegment224 GmAffineEntrySumNorm1301 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3ComparableSymbol

noncomputable def symbol (i : Fin 5) (y s : ℝ) (ξ : Fin 3 → ℝ) : M24 :=
  rowAt 1 y s (decide (s≤y)) i ξ+rowAt 2 y s (decide (s≤y)) i ξ

theorem sample (i : Fin 5) (y s : ℝ) (n : Lattice) (hn : n≠0) :
    symbol i y s (xi n)=coeff i y s n :=
  (GmLatticeSampleBinding244.lattice_sample_binding244 y s n hn (xi n) rfl i).symm

noncomputable def factor (i : Fin 5) (M r : ℝ) := if i=0 then (1:ℝ) else M*r

theorem axis : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
    max y s≤2*min y s → ∀ (ξ : Fin 3 → ℝ) (j : Fin 3) (t : ℝ),
    let r := radius (shift ξ j t)
    let f := fun u => symbol i y s (shift ξ j u)
    1≤r → 1≤max y s*r → ∀ p q : Fin 24, ContDiffAt ℝ 6 (fun u => f u p q) t ∧
      ∀ m : ℕ, m≤6 → ‖iteratedDeriv m (fun u => f u p q) t‖ ≤
          C*factor i (max y s) r*(r⁻¹)^m*Real.exp (-(|y-s| *r)/2) := by
  obtain ⟨A,hA,H⟩ := Input3ComparableBlock.block
  obtain ⟨B,hB,V⟩ := Input3ComparableRows.rows
  let C := max A B
  have hC : 0<C := lt_of_lt_of_le hA (le_max_left ..)
  refine ⟨2*C,by positivity,?_⟩
  intro i y s hy hy4 hs hs4 hcomp ξ j t r f hr hscale p q
  let M := max y s
  let E := Real.exp (-(|y-s| *r)/2)
  let β : Bool := decide (s≤y)
  let Q := fun a : ℕ => rowCurve a y s β ξ j i
  have hβ : (if β then s≤y else y≤s) := by
    by_cases h : s≤y
    · simp [β,h]
    · simp [β,h,le_of_lt (lt_of_not_ge h)]
  have hr0 : 0<r := by linarith
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have hE : 0<E := Real.exp_pos _
  have hdata (a : ℕ) (ha : a=1 ∨ a=2) :
      ContDiffAt ℝ 6 (fun u => Q a u p q) t ∧ ∀ m : ℕ, m≤6 →
        ‖iteratedDeriv m (fun u => Q a u p q) t‖ ≤ C*factor i M r*(r⁻¹)^m*E := by
    let Qa := rowCurve a y s β (shift ξ j t) j i
    have hd := V a ha y s β hy hy4 hs hs4 hβ hcomp _ j hr hscale i
    change (∀ p q, ContDiffAt ℝ 6 (fun u => Qa u p q) 0) ∧ ∀ m : ℕ, m≤6 →
      N (J m Qa)≤B*M*(r*(r⁻¹)^m)*E at hd
    have htr : Qa=fun u => Q a (t+u) := row_translate a y s β ξ j i t
    refine ⟨smooth_unshift _ t (by simpa only [htr] using hd.1 p q),?_⟩
    intro m hm
    have hN : N (J m Qa)≤C*factor i M r*(r⁻¹)^m*E := by
      by_cases hi : i=0
      · have h := (H a ha y s β hy hy4 hs hs4 hβ hcomp _ j hr hscale).2 m hm
        have heq : Qa=GmActualOrderedBlock207.blockCurve a y s β (shift ξ j t) j := by
          dsimp only [Qa]; rw [hi]; rfl
        rw [heq]
        refine h.trans ?_
        change A*((r⁻¹)^m*E)≤C*factor i M r*(r⁻¹)^m*E
        simp only [factor,if_pos hi,mul_one]
        dsimp only [C]
        linarith only [mul_le_mul_of_nonneg_right (le_max_left A B) (show 0≤(r⁻¹)^m*E by positivity)]
      · refine (hd.2 m hm).trans ?_
        simp only [factor,if_neg hi]
        have h := mul_le_mul_of_nonneg_right (le_max_right A B) (show 0≤M*r*(r⁻¹)^m*E by positivity)
        dsimp only [C]
        linarith only [h]
    have he := (entry_le (J m Qa) p q).trans hN
    rw [htr] at he
    have eq := congrFun (iteratedDeriv_comp_const_add m (fun u => Q a u p q) t) 0
    change iteratedDeriv m (fun u => Q a (t+u) p q) 0=iteratedDeriv m (fun u => Q a u p q) (t+0) at eq
    change ‖iteratedDeriv m (fun u => Q a (t+u) p q) 0‖≤_ at he
    simpa only [eq,add_zero] using he
  have h1 := hdata 1 (Or.inl rfl)
  have h2 := hdata 2 (Or.inr rfl)
  have heq : (fun u => f u p q)=(fun u => Q 1 u p q)+(fun u => Q 2 u p q) := rfl
  rw [heq]
  refine ⟨h1.1.add h2.1,?_⟩
  intro m hm
  have hm' : (m : WithTop ℕ∞)≤6 := by exact_mod_cast hm
  rw [iteratedDeriv_add (h1.1.of_le hm') (h2.1.of_le hm')]
  refine (norm_add_le _ _).trans ((add_le_add (h1.2 m hm) (h2.2 m hm)).trans_eq ?_)
  change C*factor i M r*(r⁻¹)^m*E+C*factor i M r*(r⁻¹)^m*E=2*C*factor i M r*(r⁻¹)^m*E
  ring

end Input3ComparableSymbol
