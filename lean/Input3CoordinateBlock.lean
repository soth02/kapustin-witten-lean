import Input3CoordinateInterior
import GmActualOrderedBlock207
open scoped BigOperators
open GmOffDiagSym159 GmActualOrderedBlock207 GmAffineEntrySumNorm1301 Input3EulerColumns Input3RadialCenter
set_option autoImplicit false
noncomputable section
namespace Input3CoordinateBlock

noncomputable def vb (β : Bool) : Fin 4 → Bool :=
  if β then ![true,true,false,false] else ![false,true,false,true]
noncomputable def rb (β : Bool) : Fin 4 → Bool :=
  if β then ![false,true,false,true] else ![true,true,false,false]

theorem genuine_profile (a : ℕ) (y s : ℝ) (β : Bool) (i : Fin 4) :
    profile a y s β i = fun t => tableSign i *
      F (vb β i) (rb β i) a (if β then y else s) (if β then s else y) t := by
  funext t
  cases β <;> fin_cases i <;> simp [profile,vb,rb,tableSign,F,Input3CollarBlocks.R,Input3CollarBlocks.V] <;> ring

theorem guard (β : Bool) (i : Fin 8) : degree i≤1 ∧
    (degree i=0 ∨ ¬ (vb β (slot i)=false ∧ rb β (slot i)=true)) := by
  cases β <;> fin_cases i <;> norm_num [degree,slot,vb,rb] <;> decide

noncomputable def curve (a : ℕ) (y s : ℝ) (β : Bool) (ξ : Fin 3 → ℝ) (j : Fin 3) (i : Fin 8) (t : ℝ) :=
  let ρ := Real.sqrt ((ξ j+t)^2+transverse ξ j)
  profile a y s β (slot i) ρ*((ξ (coord i)+velocity j i*t)/ρ)^degree i

theorem block :
    ∃ C : ℝ, 0<C ∧ ∀ a : ℕ, (a=1 ∨ a=2) → ∀ (y s : ℝ) (β : Bool),
      0<y → y≤4 → 0<s → s≤4 → (if β then 2*s≤y else 2*y≤s) →
      ∀ (ξ : Fin 3 → ℝ) (j : Fin 3), 1<radius ξ →
      (∀ h k, ContDiffAt ℝ 6 (fun t => blockCurve a y s β ξ j t h k) 0) ∧
      ∀ m : ℕ, 1≤m → m≤2 → N (J m (blockCurve a y s β ξ j)) ≤
        C*mass (max y s) (min y s) (radius ξ)*((radius ξ)⁻¹)^m := by
  obtain ⟨A,hA,H⟩ := Input3CoordinateInterior.angular
  let C := A*(1+W 1+W 2)
  have hC : 0<C := by dsimp [C]; have := W_nonneg 1; have := W_nonneg 2; positivity
  refine ⟨C,hC,?_⟩
  intro a ha y s β hy hy4 hs hs4 hord ξ j hr
  let x := if β then y else s
  let z := if β then s else y
  have hx : 0<x := by cases β <;> assumption
  have hz : 0<z := by cases β <;> assumption
  have hx4 : x≤4 := by cases β <;> assumption
  have hzx : 2*z≤x := by cases β <;> exact hord
  have hmax : max y s=x := by cases β <;> dsimp [x] at *; exact max_eq_right (by linarith); exact max_eq_left (by linarith)
  have hmin : min y s=z := by cases β <;> dsimp [z] at *; exact min_eq_left (by linarith); exact min_eq_right (by linarith)
  let r := radius ξ
  let ρ := fun t : ℝ => Real.sqrt ((ξ j+t)^2+transverse ξ j)
  obtain ⟨hB,hX,hrad⟩ := radial_guards ξ j hr.le
  have h0 : ρ 0 = r := by simpa [ρ,r] using hrad.symm
  have hR : 0<r := by linarith
  have hρ : ContDiffAt ℝ 6 ρ 0 := by
    apply ContDiffAt.sqrt
    · exact ((contDiffAt_const.add contDiffAt_id).pow 2).add contDiffAt_const
    · simpa using hX.ne'
  have hsmooth (i : Fin 8) : ContDiffAt ℝ 6 (curve a y s β ξ j i) 0 := by
    have hf := Input3EulerDerivatives.smooth (vb β (slot i)) (rb β (slot i)) a ha hx hz hr.le
    change ContDiffAt ℝ 6 _ r at hf
    rw [←h0] at hf
    have hp : ContDiffAt ℝ 6 (fun t => profile a y s β (slot i) (ρ t)) 0 := by
      rw [genuine_profile]
      exact contDiffAt_const.mul (hf.comp 0 hρ)
    exact hp.mul (((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div hρ
      (by rw [h0]; exact hR.ne')).pow _)
  have hleg : blockCurve a y s β ξ j = fun t => ∑ i : Fin 8, ((curve a y s β ξ j i t : ℝ):ℂ) • weights a i := by
    rw [entire_curve]
    simp only [curve,pow_zero,mul_one]
  have ht := GmFiniteMatrixLift202.finite_matrix_sixjet202 8 (curve a y s β ξ j) (weights a) hsmooth
  rw [hleg]
  refine ⟨ht.1,?_⟩
  intro m hm hm2
  have component (i : Fin 8) : |iteratedDeriv m (curve a y s β ξ j i) 0| ≤ A*mass x z r*(r⁻¹)^m := by
    obtain ⟨hd,hg⟩ := guard β i
    have hh := H (vb β (slot i)) (rb β (slot i)) a ha x z r hz hzx hx4 hr (degree i) m hd hm hm2 hg
      (ξ j) (transverse ξ j) (ξ (coord i)) (velocity j i) hB hX hrad
      ((angular_guards ξ j).2.1 i) ((angular_guards ξ j).2.2 i)
    let g : ℝ → ℝ := fun t => F (vb β (slot i)) (rb β (slot i)) a x z (ρ t)*
      ((ξ (coord i)+velocity j i*t)/ρ t)^degree i
    change |iteratedDeriv m g 0|≤_ at hh
    have hg1 : curve a y s β ξ j i = fun t => tableSign (slot i)*g t := by
      funext t; dsimp only [curve,g,ρ]; rw [genuine_profile]; ring
    rw [hg1]
    rcases tableSign_mem (slot i) with h|h
    · rw [h]; simpa only [one_mul] using hh
    · rw [h]; simpa only [neg_one_mul,iteratedDeriv_neg,abs_neg] using hh
  rw [hmax,hmin]
  apply ((ht.2 m (by omega)).2).trans
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_right (component i) (N_nonneg (weights a i)))
  have hm0 : 0≤mass x z r := by dsimp [mass]; positivity
  have hW : W a ≤ 1+W 1+W 2 := by rcases ha with rfl|rfl <;> linarith [W_nonneg 1,W_nonneg 2]
  rw [←Finset.mul_sum] at hsum
  change _ ≤ A*mass x z r*(r⁻¹)^m*W a at hsum
  change _ ≤ C*mass x z r*(r⁻¹)^m
  refine hsum.trans ?_
  dsimp only [C]
  nlinarith only [mul_le_mul_of_nonneg_left hW (by positivity : 0≤A*mass x z r*(r⁻¹)^m)]

end Input3CoordinateBlock
