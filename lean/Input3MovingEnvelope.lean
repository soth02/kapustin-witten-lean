import Input3ComparableRaw
import Input3ComparableStencil
import Input3UniformStencil
open GmOffDiagSym159 GmAffineEntrySumNorm1301 GmOffDiagOverlap159 Input3SeparatedKernel Input3UniformModes
set_option autoImplicit false
noncomputable section
namespace Input3MovingEnvelope

private theorem geometry {y s : ℝ} (hy : 0<y) (hs : 0<s) :
    |y-s|≤max y s ∧ (max y s≤2*min y s ∨ (2*s≤y ∨ 2*y≤s)) :=
  ⟨abs_le.mpr ⟨by linarith [le_max_right y s],by linarith [le_max_left y s]⟩,by
    rcases le_total y s with h|h
    · rw [max_eq_right h,min_eq_left h]; rcases le_total s (2*y) with hh|hh; exact Or.inl hh; exact Or.inr (Or.inr hh)
    · rw [max_eq_left h,min_eq_right h]; rcases le_total y (2*s) with hh|hh; exact Or.inl hh; exact Or.inr (Or.inl hh)⟩

theorem raw : ∃ A : ℝ, 0<A ∧ ∀ (i : Fin 5) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → y≠s → ∀ n : Lattice,
    N (coeff i y s n) ≤ A*(min y s/|y-s|)*Real.exp (-(lam n*|y-s|)/4) := by
  obtain ⟨B,hB,H⟩ := Input3UniformNearSymbol.rows
  obtain ⟨C,hC,K⟩ := Input3UniformCollarModes.matrix_envelope
  refine ⟨max (6*B) C,lt_of_lt_of_le hC (le_max_right ..),?_⟩
  intro i y s hy hy4 hs hs4 hn n
  let d := |y-s|
  let M := max y s
  let m := min y s
  have hm : 0<m := lt_min hy hs
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hn)
  have hl : 0≤lam n := Real.sqrt_nonneg _
  obtain ⟨hdM,hcases⟩ := geometry hy hs
  rcases hcases with hc|hc
  · have h := Input3ComparableRaw.absorb (lam n) M y d hl hy (le_max_left ..) hd hdM
    refine (H i y s hy hy4 hs hs4 n).trans ?_
    change B*(1+lam n*y)*Real.exp (-d*lam n)≤max (6*B) C*(m/d)*Real.exp (-(lam n*d)/4)
    have hfac : B*(3*M/d)≤max (6*B) C*(m/d) := by
      have hM : M≤2*m := hc
      have hh := mul_le_mul_of_nonneg_right (le_max_left (6*B) C) hm.le
      rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right hd]
      nlinarith only [hh,mul_le_mul_of_nonneg_left hM hB.le]
    nlinarith only [mul_le_mul_of_nonneg_left h hB.le,mul_le_mul_of_nonneg_right hfac (Real.exp_pos (-(lam n*d)/4)).le]
  · refine (K i y s hy hy4 hs hs4 hc n).trans ?_
    have he : Real.exp (-(lam n*M)/4)≤Real.exp (-(lam n*d)/4) := Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hdM hl])
    change C*(m/M)*Real.exp (-(lam n*M)/4)≤max (6*B) C*(m/d)*Real.exp (-(lam n*d)/4)
    apply mul_le_mul _ he (Real.exp_pos _).le (by positivity)
    gcongr
    exact le_max_right _ _

theorem stencil : ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → ∀ n : Lattice,
    N ((diff j)^[2] (coeff i y s) n)≤B*(min y s)*(weight n)⁻¹*Real.exp (-(lam n*|y-s|)/16) := by
  obtain ⟨A,hA,H⟩ := Input3ComparableStencil.envelope
  obtain ⟨C,hC,K⟩ := Input3UniformStencil.envelope
  refine ⟨max (2*A) C,lt_of_lt_of_le hC (le_max_right ..),?_⟩
  intro i j y s hy hy4 hs hs4 n
  let d := |y-s|
  let m := min y s
  let M := max y s
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have hm : 0<m := lt_min hy hs
  have hd : 0≤d := abs_nonneg _
  have hl : 0≤lam n := Real.sqrt_nonneg _
  have hw := weight_pos n
  obtain ⟨hdM,hcases⟩ := geometry hy hs
  rcases hcases with hc|hc
  · refine (H i j y s hy hy4 hs hs4 hc n).trans ?_
    have he : Real.exp (-(d*lam n)/4)≤Real.exp (-(lam n*d)/16) := Real.exp_le_exp.2 (by nlinarith only [mul_nonneg hl hd])
    have hfac : A*M≤max (2*A) C*m := by
      have h' : M≤2*m := hc
      nlinarith only [mul_le_mul_of_nonneg_left h' hA.le,mul_le_mul_of_nonneg_right (le_max_left (2*A) C) hm.le]
    change A*M*(weight n)⁻¹*Real.exp (-(d*lam n)/4)≤max (2*A) C*m*(weight n)⁻¹*Real.exp (-(lam n*d)/16)
    gcongr
  · refine (K i j y s hy hy4 hs hs4 hc n).trans ?_
    have he : Real.exp (-(lam n*M)/16)≤Real.exp (-(lam n*d)/16) := Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hdM hl])
    change C*(m/M)*M*(weight n)⁻¹*Real.exp (-(lam n*M)/16)≤max (2*A) C*m*(weight n)⁻¹*Real.exp (-(lam n*d)/16)
    rw [show C*(m/M)*M=C*m by field_simp]
    gcongr
    exact le_max_right _ _

end Input3MovingEnvelope
