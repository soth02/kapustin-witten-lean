import Input3PhysicalPDE
import Input3N2Normal
import Input3PhysicalSlope
import Input3VerticalNearSize

open KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3N2
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

theorem update_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point → E} {p : Point} {j : Fin 4} {v : E}
    (hd : HasDerivAt (fun t : ℝ => F (p+Pi.single j t)) v 0) :
    HasDerivAt (fun t : ℝ => F (Function.update p j t)) v (p j) := by
  have h := hd.scomp_of_eq (p j) ((hasDerivAt_id (p j)).sub_const (p j)) (by simp)
  have e (t : ℝ) : p+Pi.single j (t-p j) = Function.update p j t := by
    ext k
    by_cases hk : k=j
    · subst k; simp
    · simp [Pi.single_eq_of_ne hk,Function.update_of_ne hk]
  simpa [Function.comp_def,e] using h

theorem normal_residual (p q : Point) :
    physical 4 p q = opA.comp (physical 0 p q) - ((opJ 0).comp (physical 1 p q) +
      (opJ 1).comp (physical 2 p q)+(opJ 2).comp (physical 3 p q)) := by
  simpa only [near,one_smul] using normal_kernel (fun _ => 1) p q

/-- Differentiate the genuine fixed-matrix residual in any evaluation coordinate. -/
theorem normal_row_derivative (p q : Point) (j : Fin 4) {a b c d : Op}
    (h₀ : HasDerivAt (fun t : ℝ => physical 0 (p+Pi.single j t) q) a 0)
    (h₁ : HasDerivAt (fun t : ℝ => physical 1 (p+Pi.single j t) q) b 0)
    (h₂ : HasDerivAt (fun t : ℝ => physical 2 (p+Pi.single j t) q) c 0)
    (h₃ : HasDerivAt (fun t : ℝ => physical 3 (p+Pi.single j t) q) d 0) :
    HasDerivAt (fun t : ℝ => physical 4 (p+Pi.single j t) q)
      (opA.comp a-((opJ 0).comp b+(opJ 1).comp c+(opJ 2).comp d)) 0 := by
  let post := fun L : Op => ContinuousLinearMap.compL ℝ KWFmu370.St KWFmu370.St KWFmu370.St L
  have hA := (post opA).hasFDerivAt.comp_hasDerivAt _ h₀
  have hB := (post (opJ 0)).hasFDerivAt.comp_hasDerivAt _ h₁
  have hC := (post (opJ 1)).hasFDerivAt.comp_hasDerivAt _ h₂
  have hD := (post (opJ 2)).hasFDerivAt.comp_hasDerivAt _ h₃
  simp_rw [normal_residual]
  exact hA.sub ((hB.add hC).add hD)

theorem value_from_rows {S : ℝ} (hs : RawSize S) {p q : Point} (hg : Guard p q)
    (hr : rT p q ≤ p 3/16) (j : Fin 4) :
    HasDerivAt (fun t : ℝ => physical 0 (Function.update p j t) q) ((p 3)⁻¹ • physical j.succ p q) (p j) ∧
    ‖(p 3)⁻¹ • physical j.succ p q‖ ≤ S*slopeWeight 0 (p 3) (rT p q) := by
  refine ⟨update_derivative (F:=fun x => physical 0 x q) (p:=p) (j:=j) (coordinate_derivative _ _ hg j),?_⟩
  have h := hs j.succ p q hg hr
  have hy := hg.1.1
  apply (norm_smul_le ((p 3)⁻¹) (physical j.succ p q)).trans
  rw [Real.norm_eq_abs,abs_inv,abs_of_pos hy]
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hy.le)).trans_eq
  simp only [sizeWeight,slopeWeight,Fin.succ_ne_zero,if_false,if_true]
  field_simp [hy.ne']

theorem vertical_value_gradient :
    ∃ C : ℝ, 0<C ∧ ∀ (p q : Point), Guard p q → rT p q ≤ 2*|p 3-q 3| →
      rT p q ≤ p 3 → ∀ j : Fin 4,
      HasDerivAt (fun t : ℝ => physical 0 (Function.update p j t) q) ((p 3)⁻¹ • physical j.succ p q) (p j) ∧
      ‖(p 3)⁻¹ • physical j.succ p q‖ ≤ C*slopeWeight 0 (p 3) (rT p q) := by
  obtain ⟨C,hC,h⟩ := Input3UniformNearSymbol.vertical_raw_size
  refine ⟨C,hC,?_⟩
  intro p q hg hsector hr j
  refine ⟨update_derivative (F:=fun x => physical 0 x q) (p:=p) (j:=j) (coordinate_derivative _ _ hg j),?_⟩
  have hy := hg.1.1
  have hpos : 0<rT p q := lt_of_le_of_ne (Real.sqrt_nonneg _) hg.2.2.symm
  have hh := h j.succ p q hg.1 hg.2.1 hg.2.2 hsector hr
  rw [mul_assoc,(scales j.succ hy hpos).1] at hh
  apply (norm_smul_le ((p 3)⁻¹) (physical j.succ p q)).trans
  rw [Real.norm_eq_abs,abs_inv,abs_of_pos hy]
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hy.le)).trans_eq
  simp only [sizeWeight,slopeWeight,Fin.succ_ne_zero,if_false,if_true]
  field_simp [hy.ne']

end Input3NearSlope
