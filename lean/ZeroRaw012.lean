/-
Branch job `zero-raw-lean-012` (scout-3), target Z0-S-Lean.

Literal kernel certification of the ten zero-mode block restrictions of the RAW
derivative-defined physical matrix `KWPhysK2096.R096` (no `+2G` shift), for every
real `0 < h < 1`, using the ACCEPTED bridge
`KWPhysicalBridge098.R096_eq_Rtab098_all` as the only defining-object input.

Nothing here assumes a profile, an endpoint, an integrated energy, a sign, or a
Gram value: every Gram and every restriction is COMPUTED from the definitions.
-/
import PhysicalMatrixEq098
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWZeroRaw012

open KWPhysK2096 KWSparse097

/-! ## 1.  Height facts on the open interval -/

theorem sq096_sq {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : (sq096 h) ^ 2 = 1 - h ^ 2 := by
  unfold sq096
  rw [Real.sq_sqrt]
  nlinarith

theorem sq096_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < sq096 h := by
  unfold sq096
  rw [Real.sqrt_pos]
  nlinarith

theorem sq096_ne {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : sq096 h ≠ 0 := ne_of_gt (sq096_pos h0 h1)

/-! ## 2.  Literal columns and the literal unweighted finite forms -/

/-- Standard basis column of `Fin 24`. -/
noncomputable def e012 (a : Fin 24) : Fin 24 → ℝ := fun i => if i = a then (1 : ℝ) else 0

/-- A column supported on (at most) four slots.  Every column used below is an
explicit instance of this with literal coefficients. -/
noncomputable def quad012 (a b p q : Fin 24) (c1 c2 c3 c4 : ℝ) : Fin 24 → ℝ :=
  fun i => c1 * e012 a i + c2 * e012 b i + c3 * e012 p i + c4 * e012 q i

/-- The literal unweighted double finite sum `cᵀ R096(h) d`. -/
noncomputable def B012 (h : ℝ) (c d : Fin 24 → ℝ) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24, c i * R096 h i j * d j

/-- `Q012 h c = cᵀ R096(h) c`. -/
noncomputable def Q012 (h : ℝ) (c : Fin 24 → ℝ) : ℝ := B012 h c c

/-- The literal Euclidean Gram pairing of two columns. -/
noncomputable def G012 (c d : Fin 24 → ℝ) : ℝ := ∑ i : Fin 24, c i * d i

theorem e012_self (a : Fin 24) : e012 a a = 1 := by simp [e012]

theorem e012_ne {a b : Fin 24} (hab : b ≠ a) : e012 a b = 0 := by simp [e012, hab]

theorem sum_mul_e (f : Fin 24 → ℝ) (a : Fin 24) : (∑ j : Fin 24, f j * e012 a j) = f a := by
  simp only [e012, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_e_mul (f : Fin 24 → ℝ) (a : Fin 24) : (∑ i : Fin 24, e012 a i * f i) = f a := by
  simp only [e012, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem sum_mul_smul_e (f : Fin 24 → ℝ) (a : Fin 24) (c : ℝ) :
    (∑ j : Fin 24, f j * (c * e012 a j)) = c * f a := by
  have h1 : ∀ j : Fin 24, f j * (c * e012 a j) = c * (f j * e012 a j) := by intro j; ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.mul_sum, sum_mul_e]

theorem sum_smul_e_mul (f : Fin 24 → ℝ) (a : Fin 24) (c : ℝ) :
    (∑ i : Fin 24, (c * e012 a i) * f i) = c * f a := by
  have h1 : ∀ i : Fin 24, (c * e012 a i) * f i = c * (e012 a i * f i) := by intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum, sum_e_mul]

theorem sum_mul_quad (f : Fin 24 → ℝ) (a b p q : Fin 24) (c1 c2 c3 c4 : ℝ) :
    (∑ j : Fin 24, f j * quad012 a b p q c1 c2 c3 c4 j)
      = c1 * f a + c2 * f b + c3 * f p + c4 * f q := by
  have h1 : ∀ j : Fin 24, f j * quad012 a b p q c1 c2 c3 c4 j
      = f j * (c1 * e012 a j) + f j * (c2 * e012 b j)
        + f j * (c3 * e012 p j) + f j * (c4 * e012 q j) := by
    intro j; simp only [quad012]; ring
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_mul_smul_e, sum_mul_smul_e, sum_mul_smul_e, sum_mul_smul_e]

theorem sum_quad_mul (f : Fin 24 → ℝ) (a b p q : Fin 24) (c1 c2 c3 c4 : ℝ) :
    (∑ i : Fin 24, quad012 a b p q c1 c2 c3 c4 i * f i)
      = c1 * f a + c2 * f b + c3 * f p + c4 * f q := by
  have h1 : ∀ i : Fin 24, quad012 a b p q c1 c2 c3 c4 i * f i
      = (c1 * e012 a i) * f i + (c2 * e012 b i) * f i
        + (c3 * e012 p i) * f i + (c4 * e012 q i) * f i := by
    intro i; simp only [quad012]; ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_smul_e_mul, sum_smul_e_mul, sum_smul_e_mul, sum_smul_e_mul]

/-- **Literal restriction expansion.**  No matrix is assumed: the 16 entries come
out of the definition of `B012` and the definition of the columns. -/
theorem B012_quad (h : ℝ) (a b p q : Fin 24) (c1 c2 c3 c4 d1 d2 d3 d4 : ℝ) :
    B012 h (quad012 a b p q c1 c2 c3 c4) (quad012 a b p q d1 d2 d3 d4)
      = c1 * (d1 * R096 h a a + d2 * R096 h a b + d3 * R096 h a p + d4 * R096 h a q)
      + c2 * (d1 * R096 h b a + d2 * R096 h b b + d3 * R096 h b p + d4 * R096 h b q)
      + c3 * (d1 * R096 h p a + d2 * R096 h p b + d3 * R096 h p p + d4 * R096 h p q)
      + c4 * (d1 * R096 h q a + d2 * R096 h q b + d3 * R096 h q p + d4 * R096 h q q) := by
  unfold B012
  have inner : ∀ i : Fin 24,
      (∑ j : Fin 24, quad012 a b p q c1 c2 c3 c4 i * R096 h i j * quad012 a b p q d1 d2 d3 d4 j)
        = quad012 a b p q c1 c2 c3 c4 i
          * (d1 * R096 h i a + d2 * R096 h i b + d3 * R096 h i p + d4 * R096 h i q) := by
    intro i
    rw [sum_mul_quad (fun j => quad012 a b p q c1 c2 c3 c4 i * R096 h i j) a b p q d1 d2 d3 d4]
    ring
  rw [Finset.sum_congr rfl (fun i _ => inner i),
    sum_quad_mul (fun i => d1 * R096 h i a + d2 * R096 h i b + d3 * R096 h i p + d4 * R096 h i q)
      a b p q c1 c2 c3 c4]

theorem Q012_quad (h : ℝ) (a b p q : Fin 24) (c1 c2 c3 c4 : ℝ) :
    Q012 h (quad012 a b p q c1 c2 c3 c4)
      = c1 * (c1 * R096 h a a + c2 * R096 h a b + c3 * R096 h a p + c4 * R096 h a q)
      + c2 * (c1 * R096 h b a + c2 * R096 h b b + c3 * R096 h b p + c4 * R096 h b q)
      + c3 * (c1 * R096 h p a + c2 * R096 h p b + c3 * R096 h p p + c4 * R096 h p q)
      + c4 * (c1 * R096 h q a + c2 * R096 h q b + c3 * R096 h q p + c4 * R096 h q q) :=
  B012_quad h a b p q c1 c2 c3 c4 c1 c2 c3 c4

theorem G012_quad (a b p q : Fin 24) (c1 c2 c3 c4 d1 d2 d3 d4 : ℝ) :
    G012 (quad012 a b p q c1 c2 c3 c4) (quad012 a b p q d1 d2 d3 d4)
      = c1 * quad012 a b p q d1 d2 d3 d4 a + c2 * quad012 a b p q d1 d2 d3 d4 b
      + c3 * quad012 a b p q d1 d2 d3 d4 p + c4 * quad012 a b p q d1 d2 d3 d4 q := by
  unfold G012
  exact sum_quad_mul (quad012 a b p q d1 d2 d3 d4) a b p q c1 c2 c3 c4

/-! ## 3.  Literal `Fin 24` slot names (zero-based, as in the 097 table) -/

noncomputable def ii0 : Fin 24 := ⟨0, by norm_num⟩
noncomputable def ii1 : Fin 24 := ⟨1, by norm_num⟩
noncomputable def ii2 : Fin 24 := ⟨2, by norm_num⟩
noncomputable def ii4 : Fin 24 := ⟨4, by norm_num⟩
noncomputable def ii5 : Fin 24 := ⟨5, by norm_num⟩
noncomputable def ii7 : Fin 24 := ⟨7, by norm_num⟩
noncomputable def ii8 : Fin 24 := ⟨8, by norm_num⟩
noncomputable def ii10 : Fin 24 := ⟨10, by norm_num⟩
noncomputable def ii11 : Fin 24 := ⟨11, by norm_num⟩
noncomputable def ii13 : Fin 24 := ⟨13, by norm_num⟩
noncomputable def ii14 : Fin 24 := ⟨14, by norm_num⟩
noncomputable def ii16 : Fin 24 := ⟨16, by norm_num⟩
noncomputable def ii17 : Fin 24 := ⟨17, by norm_num⟩
noncomputable def ii19 : Fin 24 := ⟨19, by norm_num⟩
noncomputable def ii20 : Fin 24 := ⟨20, by norm_num⟩
noncomputable def ii21 : Fin 24 := ⟨21, by norm_num⟩
noncomputable def ii22 : Fin 24 := ⟨22, by norm_num⟩
noncomputable def ii23 : Fin 24 := ⟨23, by norm_num⟩

/-! ## 4.  Literal entries of the RAW matrix, via the ACCEPTED 098 bridge -/

theorem Rent_0_0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii0 ii0 = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_1_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii1 ii1 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_1_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii1 ii23 = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_2_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii2 ii2 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_2_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii2 ii22 = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_4_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 ii4 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_4_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 ii8 = -(4 : ℝ) * h ^ 2 + (1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_4_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 ii10 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_4_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii4 ii14 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_5_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii5 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_5_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii7 = (4 : ℝ) * h ^ 2 - (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_5_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii11 = -h ^ 3 / sq096 h ^ 3 - h / sq096 h + h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_5_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii5 ii13 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_7_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii5 = (4 : ℝ) * h ^ 2 - (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_7_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii7 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_7_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii11 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_7_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii7 ii13 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_8_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 ii4 = -(4 : ℝ) * h ^ 2 + (1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_8_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 ii8 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_8_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 ii10 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_8_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii8 ii14 = h ^ 3 / sq096 h ^ 3 + h / sq096 h - h / sq096 h ^ 3 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_10_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii4 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_10_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii8 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_10_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii10 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_10_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii10 ii14 = -(4 : ℝ) * h ^ 2 + (3 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_11_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 ii5 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_11_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 ii7 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_11_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 ii11 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_11_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii11 ii13 = (4 : ℝ) * h ^ 2 - (3 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_13_5 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 ii5 = -(2 : ℝ) * h ^ 3 / sq096 h + (2 : ℝ) * h * sq096 h + h / sq096 h - sq096 h / h + (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_13_7 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 ii7 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_13_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 ii11 = (4 : ℝ) * h ^ 2 - (3 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_13_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii13 ii13 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_14_4 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii4 = (2 : ℝ) * h ^ 3 / sq096 h - (2 : ℝ) * h * sq096 h - h / sq096 h + sq096 h / h - (1 : ℝ) / (h * sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_14_8 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii8 = 0 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_14_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii10 = -(4 : ℝ) * h ^ 2 + (3 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_14_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii14 ii14 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_16_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii16 ii16 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_16_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii16 ii20 = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_17_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii17 ii17 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_17_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii17 ii19 = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_19_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii19 ii17 = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_19_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii19 ii19 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_20_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii20 ii16 = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_20_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii20 ii20 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_21_21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii21 ii21 = -h ^ 2 / (2 : ℝ) - sq096 h ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + (2 : ℝ) * sq096 h ^ 2 / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_22_2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii22 ii2 = (1 : ℝ) - sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_22_22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii22 ii22 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_23_1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii23 ii1 = -(1 : ℝ) + sq096 h ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl
theorem Rent_23_23 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h ii23 ii23 = h ^ 2 / (2 : ℝ) + sq096 h ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / sq096 h ^ 2 + sq096 h ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1]; rfl


/-! ## 5.  The eight literal scalar zero-mode columns, their Grams and restrictions -/

/-- Literal Gram of the scalar column E0. -/
theorem gram_E0 (y : ℝ) : G012 (quad012 ii0 ii0 ii0 ii0 y 0 0 0) (quad012 ii0 ii0 ii0 ii0 y 0 0 0) = 1 * (y*y) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
  try ring

/-- Literal raw restriction of the scalar column E0. -/
theorem restr_E0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (quad012 ii0 ii0 ii0 ii0 y 0 0 0) = (y*y) * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2))) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [Q012_quad, Rent_0_0 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Sign of the scalar column E0, for EVERY real coefficient. -/
theorem sign_E0 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) : 0 ≤ Q012 h (quad012 ii0 ii0 ii0 ii0 y 0 0 0) := by
  rw [restr_E0 h h0 h1 y]
  have ht : (0:ℝ) < 1 - h^2 := by nlinarith
  have hx : (0:ℝ) < h^2 := by positivity
  apply mul_nonneg (mul_self_nonneg y)
  apply div_nonneg _ (le_of_lt (mul_pos hx ht))
  nlinarith [sq_nonneg (h^2 - 1), sq_nonneg h, sq_nonneg (h^2)]

/-- Literal Gram of the scalar column E21. -/
theorem gram_E21 (y : ℝ) : G012 (quad012 ii21 ii21 ii21 ii21 y 0 0 0) (quad012 ii21 ii21 ii21 ii21 y 0 0 0) = 1 * (y*y) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
  try ring

/-- Literal raw restriction of the scalar column E21. -/
theorem restr_E21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (quad012 ii21 ii21 ii21 ii21 y 0 0 0) = (y*y) * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2))) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [Q012_quad, Rent_21_21 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Sign of the scalar column E21, for EVERY real coefficient. -/
theorem sign_E21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) : 0 ≤ Q012 h (quad012 ii21 ii21 ii21 ii21 y 0 0 0) := by
  rw [restr_E21 h h0 h1 y]
  have ht : (0:ℝ) < 1 - h^2 := by nlinarith
  have hx : (0:ℝ) < h^2 := by positivity
  apply mul_nonneg (mul_self_nonneg y)
  apply div_nonneg _ (le_of_lt (mul_pos hx ht))
  nlinarith [sq_nonneg (h^2 - 1), sq_nonneg h, sq_nonneg (h^2)]

/-- Literal Gram of the scalar column A1. -/
theorem gram_A1 (y : ℝ) : G012 (quad012 ii1 ii23 ii1 ii23 y (1*y) 0 0) (quad012 ii1 ii23 ii1 ii23 y (1*y) 0 0) = 2 * (y*y) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
  try ring

/-- Literal raw restriction of the scalar column A1. -/
theorem restr_A1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (quad012 ii1 ii23 ii1 ii23 y (1*y) 0 0) = (y*y) * ((4 - 2*h^2) / (h^2 * (1 - h^2))) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [Q012_quad, Rent_1_1 h h0 h1, Rent_1_23 h h0 h1, Rent_23_1 h h0 h1, Rent_23_23 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Sign of the scalar column A1, for EVERY real coefficient. -/
theorem sign_A1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) : 0 ≤ Q012 h (quad012 ii1 ii23 ii1 ii23 y (1*y) 0 0) := by
  rw [restr_A1 h h0 h1 y]
  have ht : (0:ℝ) < 1 - h^2 := by nlinarith
  have hx : (0:ℝ) < h^2 := by positivity
  apply mul_nonneg (mul_self_nonneg y)
  apply div_nonneg _ (le_of_lt (mul_pos hx ht))
  nlinarith [sq_nonneg (h^2 - 1), sq_nonneg h, sq_nonneg (h^2)]

/-- Literal Gram of the scalar column A2. -/
theorem gram_A2 (y : ℝ) : G012 (quad012 ii1 ii23 ii1 ii23 y ((-1)*y) 0 0) (quad012 ii1 ii23 ii1 ii23 y ((-1)*y) 0 0) = 2 * (y*y) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
  try ring

/-- Literal raw restriction of the scalar column A2. -/
theorem restr_A2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (quad012 ii1 ii23 ii1 ii23 y ((-1)*y) 0 0) = (y*y) * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2))) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [Q012_quad, Rent_1_1 h h0 h1, Rent_1_23 h h0 h1, Rent_23_1 h h0 h1, Rent_23_23 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Sign of the scalar column A2, for EVERY real coefficient. -/
theorem sign_A2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) : 0 ≤ Q012 h (quad012 ii1 ii23 ii1 ii23 y ((-1)*y) 0 0) := by
  rw [restr_A2 h h0 h1 y]
  have ht : (0:ℝ) < 1 - h^2 := by nlinarith
  have hx : (0:ℝ) < h^2 := by positivity
  apply mul_nonneg (mul_self_nonneg y)
  apply div_nonneg _ (le_of_lt (mul_pos hx ht))
  nlinarith [sq_nonneg (h^2 - 1), sq_nonneg h, sq_nonneg (h^2)]

/-- Literal Gram of the scalar column B1. -/
theorem gram_B1 (y : ℝ) : G012 (quad012 ii2 ii22 ii2 ii22 y (1*y) 0 0) (quad012 ii2 ii22 ii2 ii22 y (1*y) 0 0) = 2 * (y*y) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
  try ring

/-- Literal raw restriction of the scalar column B1. -/
theorem restr_B1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (quad012 ii2 ii22 ii2 ii22 y (1*y) 0 0) = (y*y) * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2))) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [Q012_quad, Rent_2_2 h h0 h1, Rent_2_22 h h0 h1, Rent_22_2 h h0 h1, Rent_22_22 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Sign of the scalar column B1, for EVERY real coefficient. -/
theorem sign_B1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) : 0 ≤ Q012 h (quad012 ii2 ii22 ii2 ii22 y (1*y) 0 0) := by
  rw [restr_B1 h h0 h1 y]
  have ht : (0:ℝ) < 1 - h^2 := by nlinarith
  have hx : (0:ℝ) < h^2 := by positivity
  apply mul_nonneg (mul_self_nonneg y)
  apply div_nonneg _ (le_of_lt (mul_pos hx ht))
  nlinarith [sq_nonneg (h^2 - 1), sq_nonneg h, sq_nonneg (h^2)]

/-- Literal Gram of the scalar column B2. -/
theorem gram_B2 (y : ℝ) : G012 (quad012 ii2 ii22 ii2 ii22 y ((-1)*y) 0 0) (quad012 ii2 ii22 ii2 ii22 y ((-1)*y) 0 0) = 2 * (y*y) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
  try ring

/-- Literal raw restriction of the scalar column B2. -/
theorem restr_B2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (quad012 ii2 ii22 ii2 ii22 y ((-1)*y) 0 0) = (y*y) * ((4 - 2*h^2) / (h^2 * (1 - h^2))) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [Q012_quad, Rent_2_2 h h0 h1, Rent_2_22 h h0 h1, Rent_22_2 h h0 h1, Rent_22_22 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Sign of the scalar column B2, for EVERY real coefficient. -/
theorem sign_B2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) : 0 ≤ Q012 h (quad012 ii2 ii22 ii2 ii22 y ((-1)*y) 0 0) := by
  rw [restr_B2 h h0 h1 y]
  have ht : (0:ℝ) < 1 - h^2 := by nlinarith
  have hx : (0:ℝ) < h^2 := by positivity
  apply mul_nonneg (mul_self_nonneg y)
  apply div_nonneg _ (le_of_lt (mul_pos hx ht))
  nlinarith [sq_nonneg (h^2 - 1), sq_nonneg h, sq_nonneg (h^2)]

theorem gram_C (y : ℝ) : G012 (quad012 ii17 ii19 ii17 ii19 y (1*y) 0 0) (quad012 ii17 ii19 ii17 ii19 y (1*y) 0 0) = 2 * (y*y) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
  try ring

theorem restr_C (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (quad012 ii17 ii19 ii17 ii19 y (1*y) 0 0) = (y*y) * 8 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [Q012_quad, Rent_17_17 h h0 h1, Rent_17_19 h h0 h1, Rent_19_17 h h0 h1, Rent_19_19 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

theorem sign_C (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) : 0 ≤ Q012 h (quad012 ii17 ii19 ii17 ii19 y (1*y) 0 0) := by
  rw [restr_C h h0 h1 y]; nlinarith [mul_self_nonneg y]

theorem gram_D (y : ℝ) : G012 (quad012 ii16 ii20 ii16 ii20 y ((-1)*y) 0 0) (quad012 ii16 ii20 ii16 ii20 y ((-1)*y) 0 0) = 2 * (y*y) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
  try ring

theorem restr_D (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) :
    Q012 h (quad012 ii16 ii20 ii16 ii20 y ((-1)*y) 0 0) = (y*y) * 8 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [Q012_quad, Rent_16_16 h h0 h1, Rent_16_20 h h0 h1, Rent_20_16 h h0 h1, Rent_20_20 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

theorem sign_D (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : ℝ) : 0 ≤ Q012 h (quad012 ii16 ii20 ii16 ii20 y ((-1)*y) 0 0) := by
  rw [restr_D h h0 h1 y]; nlinarith [mul_self_nonneg y]


/-! ## 6.  The two literal zero-mode COLUMN PAIRS -/

/-- General positive-semidefiniteness certificate from a positive leading entry
and a nonnegative determinant.  No spectral theory. -/
theorem quad_nonneg {A B D y0 y1 : ℝ} (hA : 0 < A) (hdet : 0 ≤ A * D - B ^ 2) :
    0 ≤ y0 * y0 * A + y0 * y1 * (B + B) + y1 * y1 * D := by
  nlinarith [sq_nonneg (A * y0 + B * y1), mul_nonneg hdet (sq_nonneg y1), hA,
    mul_pos hA hA, sq_nonneg y1, sq_nonneg y0]


/-! ### Auxiliary exact algebra for the pair off-diagonal -/

/-- The four `s^3`-carrying entries of the two pair blocks VANISH identically on the
curve `s = sqrt(1-h^2)`; after `s^3 = (1-h^2) s` the identity is free. -/
theorem sq096_cube {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    (sq096 h) ^ 3 = (1 - h ^ 2) * sq096 h := by
  rw [pow_succ, sq096_sq h0 h1]

theorem Rz_4_10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii4 ii10 = 0 := by
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have ht : (1:ℝ) - h ^ 2 ≠ 0 := by nlinarith
  rw [Rent_4_10 h h0 h1, sq096_cube h0 h1]
  field_simp
  ring

theorem Rz_8_14 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii8 ii14 = 0 := by
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have ht : (1:ℝ) - h ^ 2 ≠ 0 := by nlinarith
  rw [Rent_8_14 h h0 h1, sq096_cube h0 h1]
  field_simp
  ring

theorem Rz_5_11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii5 ii11 = 0 := by
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have ht : (1:ℝ) - h ^ 2 ≠ 0 := by nlinarith
  rw [Rent_5_11 h h0 h1, sq096_cube h0 h1]
  field_simp
  ring

theorem Rz_7_13 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h ii7 ii13 = 0 := by
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have ht : (1:ℝ) - h ^ 2 ≠ 0 := by nlinarith
  rw [Rent_7_13 h h0 h1, sq096_cube h0 h1]
  field_simp
  ring

/-- The single surviving off-diagonal shape, as an exact scalar identity. -/
theorem offdiag_aux (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (hsq : s ^ 2 = 1 - h ^ 2) :
    2 * h ^ 3 / s - 2 * h * s - h / s + s / h - 1 / (h * s) = -4 * h * s := by
  field_simp
  linear_combination (h*s*(2*h^2+1)) * hsq

/-! ### Pair P1: columns `UP1` and `VP1` on slots 4,8,10,14 -/

/-- Literal Gram of the pair P1 is `2 I`. -/
theorem gramUU_P1 : G012 (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) = 2 := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
theorem gramUV_P1 : G012 (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) (quad012 ii4 ii8 ii10 ii14 0 0 1 1) = 0 := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
theorem gramVU_P1 : G012 (quad012 ii4 ii8 ii10 ii14 0 0 1 1) (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) = 0 := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
theorem gramVV_P1 : G012 (quad012 ii4 ii8 ii10 ii14 0 0 1 1) (quad012 ii4 ii8 ii10 ii14 0 0 1 1) = 2 := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]

/-- Literal raw restriction entry `M00` of pair P1. -/
theorem M00_P1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) = (4 + 4*h^2 + 8*h^4) / h^2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [B012_quad, Rent_4_4 h h0 h1, Rent_4_8 h h0 h1, Rent_8_4 h h0 h1, Rent_8_8 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Literal raw restriction entry `M11` of pair P1. -/
theorem M11_P1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii4 ii8 ii10 ii14 0 0 1 1) (quad012 ii4 ii8 ii10 ii14 0 0 1 1) = (14 - 20*h^2 + 8*h^4) / (1 - h^2) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [B012_quad, Rent_10_10 h h0 h1, Rent_10_14 h h0 h1, Rent_14_10 h h0 h1, Rent_14_14 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Literal raw restriction entry `M01` of pair P1: the exact off-diagonal. -/
theorem M01_P1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) (quad012 ii4 ii8 ii10 ii14 0 0 1 1) = -8 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs2 : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have aux := offdiag_aux h (sq096 h) hh hsne hs2
  rw [B012_quad, Rz_4_10 h h0 h1, Rent_4_14 h h0 h1, Rent_8_10 h h0 h1, Rz_8_14 h h0 h1]
  linear_combination 2 * aux

/-- Literal raw restriction entry `M10` of pair P1: the exact off-diagonal. -/
theorem M10_P1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii4 ii8 ii10 ii14 0 0 1 1) (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) = -8 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs2 : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have aux := offdiag_aux h (sq096 h) hh hsne hs2
  rw [B012_quad, Rent_10_4 h h0 h1, Rent_10_8 h h0 h1, Rent_14_4 h h0 h1, Rent_14_8 h h0 h1]
  linear_combination 2 * aux

/-- Literal Gram of the general pair-P1 coefficient vector. -/
theorem gram_P1 (y0 y1 : ℝ) : G012 (quad012 ii4 ii8 ii10 ii14 (y0*1) (y0*(-1)) (y1*1) (y1*1)) (quad012 ii4 ii8 ii10 ii14 (y0*1) (y0*(-1)) (y1*1) (y1*1)) = 2*(y0*y0) + 2*(y1*y1) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]; ring

/-- Literal pair-P1 restriction of an ARBITRARY real coefficient vector, in terms
of the four computed entries.  Pure finite algebra, no entry value used. -/
theorem pairQ_P1 (h : ℝ) (y0 y1 : ℝ) :
    Q012 h (quad012 ii4 ii8 ii10 ii14 (y0*1) (y0*(-1)) (y1*1) (y1*1)) = y0*y0*(B012 h (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0))
      + y0*y1*((B012 h (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) (quad012 ii4 ii8 ii10 ii14 0 0 1 1)) + (B012 h (quad012 ii4 ii8 ii10 ii14 0 0 1 1) (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0))) + y1*y1*(B012 h (quad012 ii4 ii8 ii10 ii14 0 0 1 1) (quad012 ii4 ii8 ii10 ii14 0 0 1 1)) := by
  rw [Q012_quad, B012_quad, B012_quad, B012_quad, B012_quad]
  ring

/-- **Sign of pair P1 for EVERY real coefficient vector.** -/
theorem sign_P1 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y0 y1 : ℝ) :
    0 ≤ Q012 h (quad012 ii4 ii8 ii10 ii14 (y0*1) (y0*(-1)) (y1*1) (y1*1)) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hx : (0:ℝ) < h^2 := pow_pos h0 2
  have ht : (0:ℝ) < 1 - h^2 := by nlinarith
  have hs2 : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [pairQ_P1, M00_P1 h h0 h1, M01_P1 h h0 h1, M10_P1 h h0 h1, M11_P1 h h0 h1]
  have hA : (0:ℝ) < (4 + 4*h^2 + 8*h^4) / h^2 := by
    apply div_pos _ hx; nlinarith [sq_nonneg h, sq_nonneg (h^2)]
  have hBsq : (-8 * h * sq096 h) ^ 2 = 64*h^2*(1 - h^2) := by
    have : (-8 * h * sq096 h) ^ 2 = 64*h^2*(sq096 h)^2 := by ring
    rw [this, hs2]
  have hdet : (0:ℝ) ≤ ((4 + 4*h^2 + 8*h^4) / h^2) * ((14 - 20*h^2 + 8*h^4) / (1 - h^2))
      - (-8 * h * sq096 h) ^ 2 := by
    rw [hBsq]
    have key : ((4 + 4*h^2 + 8*h^4) / h^2) * ((14 - 20*h^2 + 8*h^4) / (1 - h^2))
        - 64*h^2*(1 - h^2) = (56 - 24*h^2) / (h^2 * (1 - h^2)) := by
      field_simp
      ring
    rw [key]
    apply div_nonneg _ (le_of_lt (mul_pos hx ht))
    nlinarith
  exact quad_nonneg hA hdet

/-! ### Pair P2: columns `UP2` and `VP2` on slots 5,7,11,13 -/

/-- Literal Gram of the pair P2 is `2 I`. -/
theorem gramUU_P2 : G012 (quad012 ii5 ii7 ii11 ii13 1 1 0 0) (quad012 ii5 ii7 ii11 ii13 1 1 0 0) = 2 := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
theorem gramUV_P2 : G012 (quad012 ii5 ii7 ii11 ii13 1 1 0 0) (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) = 0 := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
theorem gramVU_P2 : G012 (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) (quad012 ii5 ii7 ii11 ii13 1 1 0 0) = 0 := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]
theorem gramVV_P2 : G012 (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) = 2 := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]

/-- Literal raw restriction entry `M00` of pair P2. -/
theorem M00_P2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii5 ii7 ii11 ii13 1 1 0 0) (quad012 ii5 ii7 ii11 ii13 1 1 0 0) = (4 + 4*h^2 + 8*h^4) / h^2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [B012_quad, Rent_5_5 h h0 h1, Rent_5_7 h h0 h1, Rent_7_5 h h0 h1, Rent_7_7 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Literal raw restriction entry `M11` of pair P2. -/
theorem M11_P2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) = (14 - 20*h^2 + 8*h^4) / (1 - h^2) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have ht : (1:ℝ) - h^2 ≠ 0 := by nlinarith
  rw [B012_quad, Rent_11_11 h h0 h1, Rent_11_13 h h0 h1, Rent_13_11 h h0 h1, Rent_13_13 h h0 h1, sq096_sq h0 h1]
  field_simp
  ring

/-- Literal raw restriction entry `M01` of pair P2: the exact off-diagonal. -/
theorem M01_P2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii5 ii7 ii11 ii13 1 1 0 0) (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) = -8 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs2 : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have aux := offdiag_aux h (sq096 h) hh hsne hs2
  rw [B012_quad, Rz_5_11 h h0 h1, Rent_5_13 h h0 h1, Rent_7_11 h h0 h1, Rz_7_13 h h0 h1]
  linear_combination 2 * aux

/-- Literal raw restriction entry `M10` of pair P2: the exact off-diagonal. -/
theorem M10_P2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) (quad012 ii5 ii7 ii11 ii13 1 1 0 0) = -8 * h * sq096 h := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne : sq096 h ≠ 0 := sq096_ne h0 h1
  have hs2 : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  have aux := offdiag_aux h (sq096 h) hh hsne hs2
  rw [B012_quad, Rent_11_5 h h0 h1, Rent_11_7 h h0 h1, Rent_13_5 h h0 h1, Rent_13_7 h h0 h1]
  linear_combination 2 * aux

/-- Literal Gram of the general pair-P2 coefficient vector. -/
theorem gram_P2 (y0 y1 : ℝ) : G012 (quad012 ii5 ii7 ii11 ii13 (y0*1) (y0*1) (y1*1) (y1*(-1))) (quad012 ii5 ii7 ii11 ii13 (y0*1) (y0*1) (y1*1) (y1*(-1))) = 2*(y0*y0) + 2*(y1*y1) := by
  rw [G012_quad]; norm_num [quad012, e012, ii0, ii1, ii2, ii4, ii5, ii7, ii8, ii10, ii11, ii13, ii14, ii16, ii17, ii19, ii20, ii21, ii22, ii23]; ring

/-- Literal pair-P2 restriction of an ARBITRARY real coefficient vector, in terms
of the four computed entries.  Pure finite algebra, no entry value used. -/
theorem pairQ_P2 (h : ℝ) (y0 y1 : ℝ) :
    Q012 h (quad012 ii5 ii7 ii11 ii13 (y0*1) (y0*1) (y1*1) (y1*(-1))) = y0*y0*(B012 h (quad012 ii5 ii7 ii11 ii13 1 1 0 0) (quad012 ii5 ii7 ii11 ii13 1 1 0 0))
      + y0*y1*((B012 h (quad012 ii5 ii7 ii11 ii13 1 1 0 0) (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1))) + (B012 h (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) (quad012 ii5 ii7 ii11 ii13 1 1 0 0))) + y1*y1*(B012 h (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1))) := by
  rw [Q012_quad, B012_quad, B012_quad, B012_quad, B012_quad]
  ring

/-- **Sign of pair P2 for EVERY real coefficient vector.** -/
theorem sign_P2 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y0 y1 : ℝ) :
    0 ≤ Q012 h (quad012 ii5 ii7 ii11 ii13 (y0*1) (y0*1) (y1*1) (y1*(-1))) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hx : (0:ℝ) < h^2 := pow_pos h0 2
  have ht : (0:ℝ) < 1 - h^2 := by nlinarith
  have hs2 : (sq096 h) ^ 2 = 1 - h ^ 2 := sq096_sq h0 h1
  rw [pairQ_P2, M00_P2 h h0 h1, M01_P2 h h0 h1, M10_P2 h h0 h1, M11_P2 h h0 h1]
  have hA : (0:ℝ) < (4 + 4*h^2 + 8*h^4) / h^2 := by
    apply div_pos _ hx; nlinarith [sq_nonneg h, sq_nonneg (h^2)]
  have hBsq : (-8 * h * sq096 h) ^ 2 = 64*h^2*(1 - h^2) := by
    have : (-8 * h * sq096 h) ^ 2 = 64*h^2*(sq096 h)^2 := by ring
    rw [this, hs2]
  have hdet : (0:ℝ) ≤ ((4 + 4*h^2 + 8*h^4) / h^2) * ((14 - 20*h^2 + 8*h^4) / (1 - h^2))
      - (-8 * h * sq096 h) ^ 2 := by
    rw [hBsq]
    have key : ((4 + 4*h^2 + 8*h^4) / h^2) * ((14 - 20*h^2 + 8*h^4) / (1 - h^2))
        - 64*h^2*(1 - h^2) = (56 - 24*h^2) / (h^2 * (1 - h^2)) := by
      field_simp
      ring
    rw [key]
    apply div_nonneg _ (le_of_lt (mul_pos hx ht))
    nlinarith
  exact quad_nonneg hA hdet

end KWZeroRaw012
