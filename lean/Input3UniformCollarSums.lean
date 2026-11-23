import Input3UniformCollarModes
import Input3LatticeShells
import Input3GeometricMoments
open scoped BigOperators
open GmOffDiagSym159 Input3SeparatedKernel Input3LatticeShells GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarSums

theorem mass :
    ∃ D : ℝ, 0<D ∧ ∀ M : ℝ, 0<M → M≤4 →
      Summable (fun n : Lattice => Real.exp (-(lam n*M)/4)) ∧
      ∑' n : Lattice, Real.exp (-(lam n*M)/4) ≤ D*(M⁻¹)^3 := by
  let D := 8*(2:ℕ).factorial*(Real.exp 1)^2*((Real.pi/96)⁻¹)^3
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro M hM hM4
  let a := Real.pi/96*M
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a≤1 := by dsimp [a]; nlinarith [mul_le_mul hM4 Real.pi_lt_four.le Real.pi_pos.le (by norm_num : (0:ℝ)≤4)]
  let f := fun n : Lattice => Real.exp (-(lam n*M)/4)
  let g := fun k : ℕ => Real.exp (-2*a*(k:ℝ))
  have h (n : Lattice) : f n ≤ g (shell n) := by
    dsimp [f,g,a]
    rw [shell_real]; apply Real.exp_le_exp.2
    nlinarith only [mul_le_mul_of_nonneg_right (Input3SecondDifference.radius_lower n) hM.le]
  have H := Input3GeometricMoments.profile 2 a ha ha1
  have hs := shell_sum f g (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) h
    ((H.1.mul_left 8).congr (fun k => by dsimp [g]; ring))
  refine ⟨hs.1,hs.2.trans ?_⟩
  have hts : (∑' k : ℕ, 8*(1+(k:ℝ))^2*g k) = 8*∑' k : ℕ, (1+(k:ℝ))^2*g k := by
    simp_rw [mul_assoc,tsum_mul_left]
  rw [hts]
  apply (mul_le_mul_of_nonneg_left H.2 (by norm_num : (0:ℝ)≤8)).trans_eq
  dsimp [D,a]
  rw [mul_inv_rev,mul_pow]
  ring

theorem row_mass :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 →
      (2*s≤y ∨ 2*y≤s) →
      Summable (fun n : Lattice => N (coeff i y s n)) ∧
      (∑' n : Lattice, N (coeff i y s n)) ≤ C*(min y s/max y s)*((max y s)⁻¹)^3 := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarModes.matrix_envelope
  obtain ⟨D,hD,S⟩ := mass
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro i y s hy hy4 hs hs4 hor
  let M := max y s
  let t := min y s/M
  have hM : 0<M := hy.trans_le (le_max_left _ _)
  have ht : 0≤t := div_nonneg (le_min hy.le hs.le) hM.le
  obtain ⟨hS,hB⟩ := S M hM (max_le hy4 hs4)
  have hdom := hS.mul_left (C*t)
  have hbound := H i y s hy hy4 hs hs4 hor
  have h := Summable.of_nonneg_of_le (fun n => N_nonneg _) hbound hdom
  refine ⟨h,(h.tsum_le_tsum hbound hdom).trans ?_⟩
  rw [tsum_mul_left]
  have h' := mul_le_mul_of_nonneg_left hB (mul_nonneg hC.le ht)
  change _ ≤ C*D*t*(M⁻¹)^3
  convert h' using 1
  ring

end Input3UniformCollarSums
