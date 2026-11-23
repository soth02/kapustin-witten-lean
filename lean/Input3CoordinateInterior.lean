import Input3RadialCenter
import GmCoordinateSixJetBound190
open scoped BigOperators
open Input3EulerColumns Input3RadialCenter
set_option autoImplicit false
noncomputable section
namespace Input3CoordinateInterior

theorem drop_constant (m : ℕ) (hm : m≠0) (f : ℝ → ℝ) (c t : ℝ) :
    iteratedDeriv m (fun u => f u-c) t=iteratedDeriv m f t := by
  rw [show (fun u => f u-c)=(fun u => -c+f u) by funext u; ring]
  exact iteratedDeriv_const_add (Nat.pos_of_ne_zero hm) _

/-- The center is constant on a degree-zero direction, and vanishes for the angular entries. -/
theorem angular :
    ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) → ∀ x z r : ℝ,
      0<z → 2*z≤x → x≤4 → 1<r → ∀ (deg m : ℕ), deg≤1 → 1≤m → m≤2 →
      (deg=0 ∨ ¬ (p=false ∧ q=true)) →
      ∀ X B u v : ℝ, 0≤B → 0<X^2+B → r=Real.sqrt (X^2+B) → |u|≤r → |v|≤1 →
      |iteratedDeriv m (fun t => F p q a x z (Real.sqrt ((X+t)^2+B))*
          ((u+v*t)/Real.sqrt ((X+t)^2+B))^deg) 0|≤C*mass x z r*(r⁻¹)^m := by
  obtain ⟨A,hA,H⟩ := all_jets
  refine ⟨120*A,by positivity,?_⟩
  intro p q a ha x z r hz hzx hx4 hr deg m hdeg hm hm2 hguard X B u v hB hX hrad hu hv
  let c := center p q a x z r
  let g := fun t => F p q a x z t-c
  have hx : 0<x := by linarith
  have hr0 : 0<r := by linarith
  have hm0 := Nat.ne_of_gt (by omega : 0<m)
  have hs : ContDiffAt ℝ 6 g r := (Input3EulerDerivatives.smooth p q a ha hx hz hr.le).sub contDiffAt_const
  have hT := GmCoordinateSixJetBound190.coordinate_sixjet_bound190 deg 0 m (by omega) (by omega)
    X B u v 0 0 r hB hX hrad hu (by simpa using hr0.le) hv (by norm_num) g hs
  simp only [pow_zero,mul_one] at hT
  have hEq : iteratedDeriv m (fun t => F p q a x z (Real.sqrt ((X+t)^2+B))*
      ((u+v*t)/Real.sqrt ((X+t)^2+B))^deg) 0 =
      iteratedDeriv m (fun t => g (Real.sqrt ((X+t)^2+B))*
      ((u+v*t)/Real.sqrt ((X+t)^2+B))^deg) 0 := by
    rcases hguard with hd|hd
    · subst deg; simp only [pow_zero,mul_one,g]
      exact (drop_constant m hm0 _ _ _).symm
    · have hh := zero hd a x z r
      simp only [g,c,hh,sub_zero]
  rw [hEq]
  refine hT.trans ?_
  have hK : 0≤A*mass x z r := by dsimp [mass]; positivity
  have Hm (k : ℕ) (hk : k≤m) :
      |iteratedDeriv k g r|/r^(m-k) ≤ A*mass x z r*(r⁻¹)^m := by
    have hb := div_le_div_of_nonneg_right (H p q a ha x z r hz hzx hx4 hr k (by omega)) (pow_nonneg hr0.le (m-k))
    convert hb using 1
    rw [mul_div_assoc,inv_pow,inv_pow,←one_div,←one_div,div_div,←pow_add,Nat.add_sub_of_le hk]
  have hS : (∑ k ∈ Finset.range (m+1), |iteratedDeriv k g r|/r^(m-k))≤
      ((m:ℝ)+1)*(A*mass x z r*(r⁻¹)^m) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (m+1), A*mass x z r*(r⁻¹)^m :=
        Finset.sum_le_sum fun k hk => Hm k (by have := Finset.mem_range.mp hk; omega)
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hS (Finset.prod_nonneg fun k _ => by positivity)).trans ?_
  interval_cases m <;> norm_num [Finset.prod_range_succ] <;>
    nlinarith only [mul_nonneg hK (inv_nonneg.mpr hr0.le),mul_nonneg hK (sq_nonneg r⁻¹)]

end Input3CoordinateInterior
