import Input3ComparableHigh
import GmCoordinateSixJetBound190
open scoped BigOperators
open Input3EulerColumns
set_option autoImplicit false
noncomputable section
namespace Input3ComparableCoordinate

noncomputable def cost (m : ℕ) := (∏ j ∈ Finset.range m, (3*(j:ℝ)+5))*((m:ℝ)+1)
noncomputable def total := 1+∑ m ∈ Finset.range 7, cost m

theorem cost_nonneg (m : ℕ) : 0≤cost m := by
  unfold cost; exact mul_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)

theorem cost_le (m : ℕ) (hm : m≤6) : cost m ≤ total := by
  have h := Finset.single_le_sum (s:=Finset.range 7) (fun j _ => cost_nonneg j) (Finset.mem_range.2 (show m<7 by omega))
  unfold total; linarith

theorem angular :
    ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) → ∀ x z r : ℝ,
      0<x → x≤4 → x≤2*z → z≤x → 1≤r → 1≤x*r → ∀ deg m : ℕ, deg≤2 → m≤6 →
      ∀ X B u v : ℝ, 0≤B → 0<X^2+B → r=Real.sqrt (X^2+B) → |u|≤r → |v|≤1 →
      |iteratedDeriv m (fun t => F p q a x z (Real.sqrt ((X+t)^2+B))*
          ((u+v*t)/Real.sqrt ((X+t)^2+B))^deg) 0|≤C*((r⁻¹)^m*Real.exp (-((x-z)*r)/2)) := by
  obtain ⟨A,hA,ha⟩ := Input3ComparableHigh.high
  have hT : 0<total := by unfold total; linarith [Finset.sum_nonneg (s:=Finset.range 7) (fun m _ => cost_nonneg m)]
  refine ⟨total*A,by positivity,?_⟩
  intro p q a ha' x z r hx hx4 hlo hhi hr hU deg m hdeg hm X B u v hB hX hrad hu hv
  have hr0 : 0<r := by linarith
  have hf := ha p q a ha' x z hx hx4 hlo hhi r hr hU
  have ht := GmCoordinateSixJetBound190.coordinate_sixjet_bound190 deg 0 m (by omega) hm
    X B u v 0 0 r hB hX hrad hu (by simpa using hr0.le) hv (by norm_num) (F p q a x z) hf.1
  simp only [pow_zero,mul_one] at ht
  let E := Real.exp (-((x-z)*r)/2)
  have hE : 0<E := Real.exp_pos _
  have hs : (∑ k ∈ Finset.range (m+1), |iteratedDeriv k (F p q a x z) r|/r^(m-k))≤
      ((m:ℝ)+1)*(A*(r⁻¹)^m*E) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (m+1), A*(r⁻¹)^m*E := by
        apply Finset.sum_le_sum
        intro k hk
        have km : k≤m := by have := Finset.mem_range.mp hk; omega
        have cancel : (r⁻¹)^k/r^(m-k)=(r⁻¹)^m := by
          rw [inv_pow,inv_pow,←one_div (r^k),←one_div (r^m),div_div,←pow_add,Nat.add_sub_of_le km]
        have h := div_le_div_of_nonneg_right (hf.2 k (km.trans hm)) (pow_nonneg hr0.le (m-k))
        refine h.trans_eq ?_
        change A*(r⁻¹)^k*E/r^(m-k)=_
        rw [←cancel]; ring
      _ = _ := by simp
  apply ht.trans ((mul_le_mul_of_nonneg_left hs (Finset.prod_nonneg fun j _ => by positivity)).trans ?_)
  have h := mul_le_mul_of_nonneg_right (cost_le m hm) (show 0≤A*(r⁻¹)^m*E by positivity)
  change _ ≤ total*A*((r⁻¹)^m*E)
  dsimp only [cost] at h
  linarith only [h]

end Input3ComparableCoordinate
