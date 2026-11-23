import Input3RemoteCenteredJets
import Input3ComparableCoordinate
import Input3CoordinateBlock
open Set Filter GmOffDiagSym159 Input3EulerColumns Input3ComparableCoordinate GmActualOrderedBlock207 Input3CoordinateBlock
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem angular_transfer {r A : ℝ} (hr : 1≤r) (hA : 0≤A) (f : ℝ→ℝ) (h : JetBound f r A)
    (deg m : ℕ) (hdeg : deg≤2) (hm : m≤6) (X B u v : ℝ) (hB : 0≤B) (hX : 0<X^2+B)
    (hrad : r=Real.sqrt (X^2+B)) (hu : |u|≤r) (hv : |v|≤1) :
    |iteratedDeriv m (fun t => f (Real.sqrt ((X+t)^2+B))*
      ((u+v*t)/Real.sqrt ((X+t)^2+B))^deg) 0| ≤ total*A*(r⁻¹)^m := by
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  have H := GmCoordinateSixJetBound190.coordinate_sixjet_bound190 deg 0 m (by omega) hm
    X B u v 0 0 r hB hX hrad hu (by simpa using hr0.le) hv (by norm_num) f h.1
  simp only [pow_zero,mul_one] at H
  have term (k : ℕ) (hk : k∈Finset.range (m+1)) : |iteratedDeriv k f r|/r^(m-k) ≤ A*(r⁻¹)^m := by
    have hkm : k≤m := by have := Finset.mem_range.mp hk;omega
    apply (div_le_iff₀ (pow_pos hr0 _)).mpr
    apply (le_of_mul_le_mul_left _ (pow_pos hr0 k))
    have hp : r^k*((r⁻¹)^m*r^(m-k))=1 := by
      rw [mul_left_comm,←pow_add,Nat.add_sub_of_le hkm,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr0.ne')]
    calc
      _ ≤ A := h.2 k (hkm.trans hm)
      _ = _ := by linear_combination -A*hp
  have S := Finset.sum_le_sum term
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at S
  refine H.trans ((mul_le_mul_of_nonneg_left S (Finset.prod_nonneg fun j _ => by positivity)).trans ?_)
  have H' := mul_le_mul_of_nonneg_right (cost_le m hm) (show 0≤A*(r⁻¹)^m by positivity)
  dsimp only [cost] at H'
  linarith only [H']

noncomputable def axisCenter (a : ℕ) (y s : ℝ) (β : Bool) (i : Fin 8) : ℝ :=
  tableSign (slot i)*central (vb β (slot i)) (rb β (slot i)) a (if β then y else s) (if β then s else y)

theorem axis_center_guard (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ) (β : Bool) (i : Fin 8) :
    degree i=0 ∨ central (vb β (slot i)) (rb β (slot i)) a (if β then y else s) (if β then s else y)=0 := by
  rcases (guard β i).2 with h|h
  · exact Or.inl h
  · exact Or.inr (by rw [principal _ _ _ ha,if_neg h,mul_zero])

noncomputable def blockCenter (a : ℕ) (y s : ℝ) (β : Bool) : M24 :=
  if β then (((s/y)^a:ℝ):ℂ) • Ec (-(a:ℤ)) else -((((y/s)^a:ℝ):ℂ) • Ec (a:ℤ))

theorem center_eq (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ) (β : Bool) :
    blockCenter a y s β=∑ i : Fin 8, ((axisCenter a y s β i:ℝ):ℂ) • weights a i := by
  cases β <;>
    simp [blockCenter,axisCenter,Fin.sum_univ_eight,principal _ _ _ ha,
      slot,vb,rb,tableSign,weights] <;> ext h k <;> simp [Matrix.smul_apply,Complex.real_smul]

end Input3RemoteFloor
