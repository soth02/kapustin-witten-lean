import Input3VerticalNearSize

open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3SeparatedKernel Input3UniformNearSymbol
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

private theorem absorption {v : ℝ} {a : ℝ} (ha : 0<a) :
    v * Real.exp (-v/a) ≤ a := by
  have h : v ≤ a*Real.exp (v/a) := by
    calc
      v = a*(v/a) := by field_simp
      _ ≤ a*Real.exp (v/a) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (v/a)]) ha.le
  calc
    _ ≤ (a*Real.exp (v/a))*Real.exp (-v/a) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = a := by rw [mul_assoc,←Real.exp_add];ring_nf;simp

/-- An absolute summable envelope after one additional tangential differentiation, uniform on
both sides of the source height. The separation g may be decreased on any open height band. -/
theorem weighted_envelope :
    ∃ A : ℝ, 0<A ∧ ∀ (i : Fin 5) (j : Fin 3) (y s g : ℝ), 0<y → y≤4 → 0<s → s≤4 →
      0<g → g≤|y-s| → ∀ n : Lattice, |xi n j| *N (coeff i y s n) ≤
        A*g⁻¹*(1+4*y/g)*Real.exp (-(lam n*g)/4) := by
  obtain ⟨C,hC,h⟩ := rows
  refine ⟨2*C,by positivity,?_⟩
  intro i j y s g hy hy4 hs hs4 hg hsep n
  let u := lam n*g
  have hl : 0≤lam n := Real.sqrt_nonneg _
  have hu : 0≤u := mul_nonneg hl hg.le
  have ex : Real.exp (-|y-s| *lam n) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by dsimp [u];nlinarith only [mul_le_mul_of_nonneg_right hsep hl])
  have h₁ : lam n * Real.exp (-u/2) ≤ 2*g⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hg]
    simpa [u,mul_assoc,mul_left_comm,mul_comm] using absorption (v:=u) (a:=2) (by norm_num)
  have h₂ : (1+lam n*y)*Real.exp (-u/4) ≤ 1+4*y/g := by
    have e : Real.exp (-u/4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have u4 := mul_le_mul_of_nonneg_right (absorption (v:=u) (a:=4) (by norm_num)) (div_nonneg hy.le hg.le)
    have eq : u*(y/g)=lam n*y := by dsimp [u];field_simp;ring
    rw [add_mul,one_mul,←eq]
    convert add_le_add e u4 using 1 <;> ring
  have e : Real.exp (-u) = Real.exp (-u/2)*Real.exp (-u/4)*Real.exp (-u/4) := by
    rw [←Real.exp_add,←Real.exp_add];congr 1;ring
  calc
    _ ≤ lam n * (C*(1+lam n*y)*Real.exp (-|y-s| *lam n)) :=
      mul_le_mul (Input3HRGuard.abs_xi_le_lam244 n j) (h i y s hy hy4 hs hs4 n)
        (N_nonneg _) hl
    _ ≤ lam n * (C*(1+lam n*y)*Real.exp (-u)) := by gcongr
    _ = C*(lam n*Real.exp (-u/2))*((1+lam n*y)*Real.exp (-u/4))*Real.exp (-u/4) := by rw [e];ring
    _ ≤ C*(2*g⁻¹)*(1+4*y/g)*Real.exp (-u/4) := by gcongr
    _ = _ := by dsimp [u];ring

theorem weighted_mass :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ), 0<y → y<4 → 0<s → s<4 → y≠s →
      Summable (fun n : Lattice => |xi n j| *N (coeff i y s n)) ∧
      ∑' n : Lattice, |xi n j| *N (coeff i y s n) ≤ C*(1+4*y/|y-s|)*((|y-s|)⁻¹)^4 := by
  obtain ⟨A,hA,h⟩ := weighted_envelope
  obtain ⟨B,hB,hm⟩ := Input3UniformCollarSums.mass
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro i j y s hy hy4 hs hs4 hne
  let d := |y-s|
  have hd : 0<d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hd4 : d≤4 := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hsum,hM⟩ := hm d hd hd4
  let K := A*d⁻¹*(1+4*y/d)
  have hK : 0≤K := by dsimp [K];positivity
  have dom := h i j y s d hy hy4.le hs hs4.le hd le_rfl
  have sK := hsum.mul_left K
  have hi := Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (N_nonneg _)) dom sK
  refine ⟨hi,(hi.tsum_le_tsum dom sK).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hM hK).trans_eq (by dsimp [K,d];ring)

end Input3NearSlope
