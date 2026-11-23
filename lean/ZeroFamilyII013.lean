/-
Job `zero-familyii-gram-repair-013` (branch parent, slot scout-4).

Z0-II-Lean, REPAIR attempt.  Fresh owned sources; NO object of the failed
`ZeroFamilyII012` packet is imported.  The only mathematical dependency is the
accepted 098 bridge `KWPhysicalBridge098.R096_eq_Rtab098_all`, which needs
exactly `0 < h`, `h < 1` and arbitrary `Fin 24` indices.

Repair mechanism against the diagnosed generated-axiom census failure: EVERY
owned definition is explicitly `noncomputable` inside a `noncomputable section`,
so the compiler emits no `Finset.sum._at.… _spec` / `Multiset.sum._at.… _spec`
constants for the finite real sums.

Zero-based coordinates throughout (the written 011 certificate uses one-based
`y₁,y₂,y₃`; here they are `y 0, y 1, y 2`).
-/
import PhysicalMatrixEq098

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWZeroFamilyII013

open KWPhysK2096 KWSparse097

noncomputable section

/-! ### Literal columns, Gram target, restriction and quadratic form -/

/-- `G = diag(1,1,2)`, the Euclidean Gram of both family-II column triples. -/
noncomputable def G013 : Fin 3 → Fin 3 → ℝ :=
  fun a b => if a = b then (if a = 2 then 2 else 1) else 0

/-- `T = (e3, e9, e17 - e19)` as literal `Fin 24` coordinate vectors. -/
noncomputable def colT : Fin 3 → Fin 24 → ℝ :=
  ![ fun i => if i = 3 then 1 else 0,
     fun i => if i = 9 then 1 else 0,
     fun i => (if i = 17 then 1 else 0) - (if i = 19 then 1 else 0) ]

/-- `T' = (e6, e12, e16 + e20)` as literal `Fin 24` coordinate vectors. -/
noncomputable def colTp : Fin 3 → Fin 24 → ℝ :=
  ![ fun i => if i = 6 then 1 else 0,
     fun i => if i = 12 then 1 else 0,
     fun i => (if i = 16 then 1 else 0) + (if i = 20 then 1 else 0) ]

/-- The literal double finite contraction of the ACTUAL physical `R096`. -/
noncomputable def Mres (c : Fin 3 → Fin 24 → ℝ) (h : ℝ) (a b : Fin 3) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24, c a i * R096 h i j * c b j

/-- The literal unweighted double `Fin 3` sum. -/
noncomputable def Q013 (A : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, y a * A a b * y b

/-! ### Column contraction lemmas -/

theorem colT0 (i : Fin 24) : colT 0 i = if i = 3 then 1 else 0 := rfl
theorem colT1 (i : Fin 24) : colT 1 i = if i = 9 then 1 else 0 := rfl
theorem colT2 (i : Fin 24) :
    colT 2 i = (if i = 17 then 1 else 0) - (if i = 19 then 1 else 0) := rfl
theorem colTp0 (i : Fin 24) : colTp 0 i = if i = 6 then 1 else 0 := rfl
theorem colTp1 (i : Fin 24) : colTp 1 i = if i = 12 then 1 else 0 := rfl
theorem colTp2 (i : Fin 24) :
    colTp 2 i = (if i = 16 then 1 else 0) + (if i = 20 then 1 else 0) := rfl

theorem lsumT0 (f : Fin 24 → ℝ) : (∑ i : Fin 24, colT 0 i * f i) = f 3 := by
  simp [colT0, ite_mul]
theorem lsumT1 (f : Fin 24 → ℝ) : (∑ i : Fin 24, colT 1 i * f i) = f 9 := by
  simp [colT1, ite_mul]
theorem lsumT2 (f : Fin 24 → ℝ) :
    (∑ i : Fin 24, colT 2 i * f i) = f 17 - f 19 := by
  simp [colT2, sub_mul, ite_mul, Finset.sum_sub_distrib]
theorem lsumTp0 (f : Fin 24 → ℝ) : (∑ i : Fin 24, colTp 0 i * f i) = f 6 := by
  simp [colTp0, ite_mul]
theorem lsumTp1 (f : Fin 24 → ℝ) : (∑ i : Fin 24, colTp 1 i * f i) = f 12 := by
  simp [colTp1, ite_mul]
theorem lsumTp2 (f : Fin 24 → ℝ) :
    (∑ i : Fin 24, colTp 2 i * f i) = f 16 + f 20 := by
  simp [colTp2, add_mul, ite_mul, Finset.sum_add_distrib]

theorem rsumT0 (f : Fin 24 → ℝ) : (∑ j : Fin 24, f j * colT 0 j) = f 3 := by
  simp [colT0, mul_ite]
theorem rsumT1 (f : Fin 24 → ℝ) : (∑ j : Fin 24, f j * colT 1 j) = f 9 := by
  simp [colT1, mul_ite]
theorem rsumT2 (f : Fin 24 → ℝ) :
    (∑ j : Fin 24, f j * colT 2 j) = f 17 - f 19 := by
  simp [colT2, mul_sub, mul_ite, Finset.sum_sub_distrib]
theorem rsumTp0 (f : Fin 24 → ℝ) : (∑ j : Fin 24, f j * colTp 0 j) = f 6 := by
  simp [colTp0, mul_ite]
theorem rsumTp1 (f : Fin 24 → ℝ) : (∑ j : Fin 24, f j * colTp 1 j) = f 12 := by
  simp [colTp1, mul_ite]
theorem rsumTp2 (f : Fin 24 → ℝ) :
    (∑ j : Fin 24, f j * colTp 2 j) = f 16 + f 20 := by
  simp [colTp2, mul_add, mul_ite, Finset.sum_add_distrib]

/-! ### The two literal Euclidean Gram identities (the repaired clause) -/

theorem gT00 :
    (∑ i : Fin 24, colT 0 i * colT 0 i) = G013 0 0 := by
  rw [lsumT0]
  norm_num (config := { decide := true }) [colT0, G013]

theorem gT01 :
    (∑ i : Fin 24, colT 0 i * colT 1 i) = G013 0 1 := by
  rw [lsumT0]
  norm_num (config := { decide := true }) [colT1, G013]

theorem gT02 :
    (∑ i : Fin 24, colT 0 i * colT 2 i) = G013 0 2 := by
  rw [lsumT0]
  norm_num (config := { decide := true }) [colT2, G013]

theorem gT10 :
    (∑ i : Fin 24, colT 1 i * colT 0 i) = G013 1 0 := by
  rw [lsumT1]
  norm_num (config := { decide := true }) [colT0, G013]

theorem gT11 :
    (∑ i : Fin 24, colT 1 i * colT 1 i) = G013 1 1 := by
  rw [lsumT1]
  norm_num (config := { decide := true }) [colT1, G013]

theorem gT12 :
    (∑ i : Fin 24, colT 1 i * colT 2 i) = G013 1 2 := by
  rw [lsumT1]
  norm_num (config := { decide := true }) [colT2, G013]

theorem gT20 :
    (∑ i : Fin 24, colT 2 i * colT 0 i) = G013 2 0 := by
  rw [lsumT2]
  norm_num (config := { decide := true }) [colT0, G013]

theorem gT21 :
    (∑ i : Fin 24, colT 2 i * colT 1 i) = G013 2 1 := by
  rw [lsumT2]
  norm_num (config := { decide := true }) [colT1, G013]

theorem gT22 :
    (∑ i : Fin 24, colT 2 i * colT 2 i) = G013 2 2 := by
  rw [lsumT2]
  norm_num (config := { decide := true }) [colT2, G013]

/-- **Literal Euclidean Gram identity for T = (e3, e9, e17 - e19).**
No Gram premise: the sum over the literal `Fin 24` columns is computed. -/
theorem gramT (a b : Fin 3) :
    (∑ i : Fin 24, colT a i * colT b i) = G013 a b := by
  fin_cases a <;> fin_cases b <;> first | exact gT00 | exact gT01 | exact gT02 | exact gT10 | exact gT11 | exact gT12 | exact gT20 | exact gT21 | exact gT22

theorem gTp00 :
    (∑ i : Fin 24, colTp 0 i * colTp 0 i) = G013 0 0 := by
  rw [lsumTp0]
  norm_num (config := { decide := true }) [colTp0, G013]

theorem gTp01 :
    (∑ i : Fin 24, colTp 0 i * colTp 1 i) = G013 0 1 := by
  rw [lsumTp0]
  norm_num (config := { decide := true }) [colTp1, G013]

theorem gTp02 :
    (∑ i : Fin 24, colTp 0 i * colTp 2 i) = G013 0 2 := by
  rw [lsumTp0]
  norm_num (config := { decide := true }) [colTp2, G013]

theorem gTp10 :
    (∑ i : Fin 24, colTp 1 i * colTp 0 i) = G013 1 0 := by
  rw [lsumTp1]
  norm_num (config := { decide := true }) [colTp0, G013]

theorem gTp11 :
    (∑ i : Fin 24, colTp 1 i * colTp 1 i) = G013 1 1 := by
  rw [lsumTp1]
  norm_num (config := { decide := true }) [colTp1, G013]

theorem gTp12 :
    (∑ i : Fin 24, colTp 1 i * colTp 2 i) = G013 1 2 := by
  rw [lsumTp1]
  norm_num (config := { decide := true }) [colTp2, G013]

theorem gTp20 :
    (∑ i : Fin 24, colTp 2 i * colTp 0 i) = G013 2 0 := by
  rw [lsumTp2]
  norm_num (config := { decide := true }) [colTp0, G013]

theorem gTp21 :
    (∑ i : Fin 24, colTp 2 i * colTp 1 i) = G013 2 1 := by
  rw [lsumTp2]
  norm_num (config := { decide := true }) [colTp1, G013]

theorem gTp22 :
    (∑ i : Fin 24, colTp 2 i * colTp 2 i) = G013 2 2 := by
  rw [lsumTp2]
  norm_num (config := { decide := true }) [colTp2, G013]

/-- **Literal Euclidean Gram identity for T' = (e6, e12, e16 + e20).**
No Gram premise: the sum over the literal `Fin 24` columns is computed. -/
theorem gramTp (a b : Fin 3) :
    (∑ i : Fin 24, colTp a i * colTp b i) = G013 a b := by
  fin_cases a <;> fin_cases b <;> first | exact gTp00 | exact gTp01 | exact gTp02 | exact gTp10 | exact gTp11 | exact gTp12 | exact gTp20 | exact gTp21 | exact gTp22

/-! ### The literal physical restriction, through the accepted 098 bridge -/

theorem Mres_val (c : Fin 3 → Fin 24 → ℝ) (h : ℝ) (a b : Fin 3) :
    Mres c h a b = ∑ i : Fin 24, c a i * (∑ j : Fin 24, R096 h i j * c b j) := by
  unfold Mres
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The `(0,0)` entry of the family-II block is literally the physical `R096 h 3 3`. -/
theorem MT00_gate (h : ℝ) : Mres colT h 0 0 = R096 h 3 3 := by
  rw [Mres_val]
  simp only [rsumT0]
  exact lsumT0 _

theorem idx3 : (3 : Fin 24).val = 3 := rfl

theorem arm33 (h s : ℝ) : Rtab097N 3 3 h s =
    -h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * s ^ 2 / h ^ 2 := rfl

theorem s_pos013 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < sq096 h := by
  have hx : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  simpa [sq096] using Real.sqrt_pos.mpr hx

theorem s_sq013 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : (sq096 h) ^ 2 = 1 - h ^ 2 := by
  have hx : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith
  simpa [sq096] using Real.sq_sqrt hx

/-- **Literal physical restriction.**  The actual derivative-defined `R096 h 3 3`,
transported through the accepted 098 bridge and evaluated on `0 < h < 1`. -/
theorem R33v (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 3 3 = 2 * (1 - h ^ 2) / h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1, Rtab097_def, idx3, arm33,
    s_sq013 h0 h1]
  field_simp
  ring

/-- The physical `(0,0)` restriction of the family-II block, unconditional on `0<h<1`. -/
theorem MT00_val (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    Mres colT h 0 0 = 2 * (1 - h ^ 2) / h ^ 2 := by
  rw [MT00_gate, R33v h h0 h1]

/-! ### Bridge to the ACTUAL physical `R096`, and the literal frozen 097 table arms -/

theorem Rv (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    R096 h i j = Rtab097N i.val j.val h (sq096 h) := by
  rw [KWPhysicalBridge098.R096_eq_Rtab098_all h h0 h1 i j, Rtab097_def]

theorem arm_3_3 (h s : ℝ) : Rtab097N 3 3 h s = -h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * s ^ 2 / h ^ 2 := rfl
theorem arm_3_9 (h s : ℝ) : Rtab097N 3 9 h s = -h ^ 3 / s ^ 3 - h / s + h / s ^ 3 := rfl
theorem arm_3_17 (h s : ℝ) : Rtab097N 3 17 h s = -(2 : ℝ) * h := rfl
theorem arm_3_19 (h s : ℝ) : Rtab097N 3 19 h s = (2 : ℝ) * h := rfl
theorem arm_9_3 (h s : ℝ) : Rtab097N 9 3 h s = 0 := rfl
theorem arm_9_9 (h s : ℝ) : Rtab097N 9 9 h s = -h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / s ^ 2 + (2 : ℝ) * s ^ 2 / h ^ 2 := rfl
theorem arm_9_17 (h s : ℝ) : Rtab097N 9 17 h s = -h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2 := rfl
theorem arm_9_19 (h s : ℝ) : Rtab097N 9 19 h s = h ^ 2 / s - s - (1 : ℝ) / s - (2 : ℝ) * s / h ^ 2 := rfl
theorem arm_17_3 (h s : ℝ) : Rtab097N 17 3 h s = -(2 : ℝ) * h := rfl
theorem arm_17_9 (h s : ℝ) : Rtab097N 17 9 h s = -h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2 := rfl
theorem arm_17_17 (h s : ℝ) : Rtab097N 17 17 h s = h ^ 2 / (2 : ℝ) + s ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem arm_17_19 (h s : ℝ) : Rtab097N 17 19 h s = (1 : ℝ) - s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem arm_19_3 (h s : ℝ) : Rtab097N 19 3 h s = (2 : ℝ) * h := rfl
theorem arm_19_9 (h s : ℝ) : Rtab097N 19 9 h s = h ^ 2 / s - s - (1 : ℝ) / s - (2 : ℝ) * s / h ^ 2 := rfl
theorem arm_19_17 (h s : ℝ) : Rtab097N 19 17 h s = (1 : ℝ) - s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := rfl
theorem arm_19_19 (h s : ℝ) : Rtab097N 19 19 h s = h ^ 2 / (2 : ℝ) + s ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem arm_6_6 (h s : ℝ) : Rtab097N 6 6 h s = -h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * s ^ 2 / h ^ 2 := rfl
theorem arm_6_12 (h s : ℝ) : Rtab097N 6 12 h s = h ^ 3 / s ^ 3 + h / s - h / s ^ 3 := rfl
theorem arm_6_16 (h s : ℝ) : Rtab097N 6 16 h s = (2 : ℝ) * h := rfl
theorem arm_6_20 (h s : ℝ) : Rtab097N 6 20 h s = (2 : ℝ) * h := rfl
theorem arm_12_6 (h s : ℝ) : Rtab097N 12 6 h s = 0 := rfl
theorem arm_12_12 (h s : ℝ) : Rtab097N 12 12 h s = -h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / s ^ 2 + (2 : ℝ) * s ^ 2 / h ^ 2 := rfl
theorem arm_12_16 (h s : ℝ) : Rtab097N 12 16 h s = -h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2 := rfl
theorem arm_12_20 (h s : ℝ) : Rtab097N 12 20 h s = -h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2 := rfl
theorem arm_16_6 (h s : ℝ) : Rtab097N 16 6 h s = (2 : ℝ) * h := rfl
theorem arm_16_12 (h s : ℝ) : Rtab097N 16 12 h s = -h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2 := rfl
theorem arm_16_16 (h s : ℝ) : Rtab097N 16 16 h s = h ^ 2 / (2 : ℝ) + s ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem arm_16_20 (h s : ℝ) : Rtab097N 16 20 h s = -(1 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem arm_20_6 (h s : ℝ) : Rtab097N 20 6 h s = (2 : ℝ) * h := rfl
theorem arm_20_12 (h s : ℝ) : Rtab097N 20 12 h s = -h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2 := rfl
theorem arm_20_16 (h s : ℝ) : Rtab097N 20 16 h s = -(1 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl
theorem arm_20_20 (h s : ℝ) : Rtab097N 20 20 h s = h ^ 2 / (2 : ℝ) + s ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := rfl

theorem R_3_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 3 3 = -h ^ 2 / (2 : ℝ) - (sq096 h) ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * (sq096 h) ^ 2 / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_3_3 h (sq096 h)

theorem R_3_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 3 9 = -h ^ 3 / (sq096 h) ^ 3 - h / (sq096 h) + h / (sq096 h) ^ 3 := by
  rw [Rv h h0 h1]; exact arm_3_9 h (sq096 h)

theorem R_3_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 3 17 = -(2 : ℝ) * h := by
  rw [Rv h h0 h1]; exact arm_3_17 h (sq096 h)

theorem R_3_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 3 19 = (2 : ℝ) * h := by
  rw [Rv h h0 h1]; exact arm_3_19 h (sq096 h)

theorem R_9_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 9 3 = 0 := by
  rw [Rv h h0 h1]; exact arm_9_3 h (sq096 h)

theorem R_9_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 9 9 = -h ^ 2 / (2 : ℝ) - (sq096 h) ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / (sq096 h) ^ 2 + (2 : ℝ) * (sq096 h) ^ 2 / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_9_9 h (sq096 h)

theorem R_9_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 9 17 = -h ^ 2 / (sq096 h) + (sq096 h) + (1 : ℝ) / (sq096 h) + (2 : ℝ) * (sq096 h) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_9_17 h (sq096 h)

theorem R_9_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 9 19 = h ^ 2 / (sq096 h) - (sq096 h) - (1 : ℝ) / (sq096 h) - (2 : ℝ) * (sq096 h) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_9_19 h (sq096 h)

theorem R_17_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 17 3 = -(2 : ℝ) * h := by
  rw [Rv h h0 h1]; exact arm_17_3 h (sq096 h)

theorem R_17_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 17 9 = -h ^ 2 / (sq096 h) + (sq096 h) + (1 : ℝ) / (sq096 h) + (2 : ℝ) * (sq096 h) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_17_9 h (sq096 h)

theorem R_17_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 17 17 = h ^ 2 / (2 : ℝ) + (sq096 h) ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_17_17 h (sq096 h)

theorem R_17_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 17 19 = (1 : ℝ) - (sq096 h) ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_17_19 h (sq096 h)

theorem R_19_3 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 19 3 = (2 : ℝ) * h := by
  rw [Rv h h0 h1]; exact arm_19_3 h (sq096 h)

theorem R_19_9 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 19 9 = h ^ 2 / (sq096 h) - (sq096 h) - (1 : ℝ) / (sq096 h) - (2 : ℝ) * (sq096 h) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_19_9 h (sq096 h)

theorem R_19_17 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 19 17 = (1 : ℝ) - (sq096 h) ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_19_17 h (sq096 h)

theorem R_19_19 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 19 19 = h ^ 2 / (2 : ℝ) + (sq096 h) ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_19_19 h (sq096 h)

theorem R_6_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 6 6 = -h ^ 2 / (2 : ℝ) - (sq096 h) ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * (sq096 h) ^ 2 / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_6_6 h (sq096 h)

theorem R_6_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 6 12 = h ^ 3 / (sq096 h) ^ 3 + h / (sq096 h) - h / (sq096 h) ^ 3 := by
  rw [Rv h h0 h1]; exact arm_6_12 h (sq096 h)

theorem R_6_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 6 16 = (2 : ℝ) * h := by
  rw [Rv h h0 h1]; exact arm_6_16 h (sq096 h)

theorem R_6_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 6 20 = (2 : ℝ) * h := by
  rw [Rv h h0 h1]; exact arm_6_20 h (sq096 h)

theorem R_12_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 12 6 = 0 := by
  rw [Rv h h0 h1]; exact arm_12_6 h (sq096 h)

theorem R_12_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 12 12 = -h ^ 2 / (2 : ℝ) - (sq096 h) ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / (sq096 h) ^ 2 + (2 : ℝ) * (sq096 h) ^ 2 / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_12_12 h (sq096 h)

theorem R_12_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 12 16 = -h ^ 2 / (sq096 h) + (sq096 h) + (1 : ℝ) / (sq096 h) + (2 : ℝ) * (sq096 h) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_12_16 h (sq096 h)

theorem R_12_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 12 20 = -h ^ 2 / (sq096 h) + (sq096 h) + (1 : ℝ) / (sq096 h) + (2 : ℝ) * (sq096 h) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_12_20 h (sq096 h)

theorem R_16_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 16 6 = (2 : ℝ) * h := by
  rw [Rv h h0 h1]; exact arm_16_6 h (sq096 h)

theorem R_16_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 16 12 = -h ^ 2 / (sq096 h) + (sq096 h) + (1 : ℝ) / (sq096 h) + (2 : ℝ) * (sq096 h) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_16_12 h (sq096 h)

theorem R_16_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 16 16 = h ^ 2 / (2 : ℝ) + (sq096 h) ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_16_16 h (sq096 h)

theorem R_16_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 16 20 = -(1 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_16_20 h (sq096 h)

theorem R_20_6 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 20 6 = (2 : ℝ) * h := by
  rw [Rv h h0 h1]; exact arm_20_6 h (sq096 h)

theorem R_20_12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 20 12 = -h ^ 2 / (sq096 h) + (sq096 h) + (1 : ℝ) / (sq096 h) + (2 : ℝ) * (sq096 h) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_20_12 h (sq096 h)

theorem R_20_16 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 20 16 = -(1 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_20_16 h (sq096 h)

theorem R_20_20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    R096 h 20 20 = h ^ 2 / (2 : ℝ) + (sq096 h) ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (sq096 h) ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2 := by
  rw [Rv h h0 h1]; exact arm_20_20 h (sq096 h)

/-! ### The literal double contraction, entry by entry -/

theorem MT00 (h : ℝ) : Mres colT h 0 0 = R096 h 3 3 := by
  rw [Mres_val]; simp only [rsumT0]; exact lsumT0 _

theorem MT01 (h : ℝ) : Mres colT h 0 1 = R096 h 3 9 := by
  rw [Mres_val]; simp only [rsumT1]; exact lsumT0 _

theorem MT02 (h : ℝ) : Mres colT h 0 2 = R096 h 3 17 - R096 h 3 19 := by
  rw [Mres_val]; simp only [rsumT2]; exact lsumT0 _

theorem MT10 (h : ℝ) : Mres colT h 1 0 = R096 h 9 3 := by
  rw [Mres_val]; simp only [rsumT0]; exact lsumT1 _

theorem MT11 (h : ℝ) : Mres colT h 1 1 = R096 h 9 9 := by
  rw [Mres_val]; simp only [rsumT1]; exact lsumT1 _

theorem MT12 (h : ℝ) : Mres colT h 1 2 = R096 h 9 17 - R096 h 9 19 := by
  rw [Mres_val]; simp only [rsumT2]; exact lsumT1 _

theorem MT20 (h : ℝ) : Mres colT h 2 0 = (R096 h 17 3) - (R096 h 19 3) := by
  rw [Mres_val]; simp only [rsumT0]; exact lsumT2 _

theorem MT21 (h : ℝ) : Mres colT h 2 1 = (R096 h 17 9) - (R096 h 19 9) := by
  rw [Mres_val]; simp only [rsumT1]; exact lsumT2 _

theorem MT22 (h : ℝ) : Mres colT h 2 2 = (R096 h 17 17 - R096 h 17 19) - (R096 h 19 17 - R096 h 19 19) := by
  rw [Mres_val]; simp only [rsumT2]; exact lsumT2 _

theorem MP00 (h : ℝ) : Mres colTp h 0 0 = R096 h 6 6 := by
  rw [Mres_val]; simp only [rsumTp0]; exact lsumTp0 _

theorem MP01 (h : ℝ) : Mres colTp h 0 1 = R096 h 6 12 := by
  rw [Mres_val]; simp only [rsumTp1]; exact lsumTp0 _

theorem MP02 (h : ℝ) : Mres colTp h 0 2 = R096 h 6 16 + R096 h 6 20 := by
  rw [Mres_val]; simp only [rsumTp2]; exact lsumTp0 _

theorem MP10 (h : ℝ) : Mres colTp h 1 0 = R096 h 12 6 := by
  rw [Mres_val]; simp only [rsumTp0]; exact lsumTp1 _

theorem MP11 (h : ℝ) : Mres colTp h 1 1 = R096 h 12 12 := by
  rw [Mres_val]; simp only [rsumTp1]; exact lsumTp1 _

theorem MP12 (h : ℝ) : Mres colTp h 1 2 = R096 h 12 16 + R096 h 12 20 := by
  rw [Mres_val]; simp only [rsumTp2]; exact lsumTp1 _

theorem MP20 (h : ℝ) : Mres colTp h 2 0 = (R096 h 16 6) + (R096 h 20 6) := by
  rw [Mres_val]; simp only [rsumTp0]; exact lsumTp2 _

theorem MP21 (h : ℝ) : Mres colTp h 2 1 = (R096 h 16 12) + (R096 h 20 12) := by
  rw [Mres_val]; simp only [rsumTp1]; exact lsumTp2 _

theorem MP22 (h : ℝ) : Mres colTp h 2 2 = (R096 h 16 16 + R096 h 16 20) + (R096 h 20 16 + R096 h 20 20) := by
  rw [Mres_val]; simp only [rsumTp2]; exact lsumTp2 _

/-! ### The entries of `G = diag(1,1,2)` -/

theorem Gv00 : G013 0 0 = 1 := by norm_num (config := { decide := true }) [G013]
theorem Gv01 : G013 0 1 = 0 := by norm_num (config := { decide := true }) [G013]
theorem Gv02 : G013 0 2 = 0 := by norm_num (config := { decide := true }) [G013]
theorem Gv10 : G013 1 0 = 0 := by norm_num (config := { decide := true }) [G013]
theorem Gv11 : G013 1 1 = 1 := by norm_num (config := { decide := true }) [G013]
theorem Gv12 : G013 1 2 = 0 := by norm_num (config := { decide := true }) [G013]
theorem Gv20 : G013 2 0 = 0 := by norm_num (config := { decide := true }) [G013]
theorem Gv21 : G013 2 1 = 0 := by norm_num (config := { decide := true }) [G013]
theorem Gv22 : G013 2 2 = 2 := by norm_num (config := { decide := true }) [G013]

/-! ### Curve facts and the two reciprocal normalizations -/

theorem sne013 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : sq096 h ≠ 0 := ne_of_gt (s_pos013 h0 h1)

theorem one_sub_ne013 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : (1 : ℝ) - h ^ 2 ≠ 0 := by
  rw [← s_sq013 h0 h1]; exact pow_ne_zero 2 (sne013 h0 h1)

theorem cube013 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    (sq096 h) ^ 3 = (1 - h ^ 2) * sq096 h := by
  rw [pow_succ, s_sq013 h0 h1]

theorem inv1_013 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x : ℝ) :
    x / sq096 h = x * sq096 h / (1 - h ^ 2) := by
  have hsne := sne013 h0 h1
  rw [← s_sq013 h0 h1]
  field_simp
  ring

theorem inv3_013 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x : ℝ) :
    x / (sq096 h) ^ 3 = x * sq096 h / ((1 - h ^ 2) ^ 2) := by
  have hsne := sne013 h0 h1
  rw [← s_sq013 h0 h1]
  field_simp
  ring

/-- On the curve the `(0,1)` physical entries vanish; this is where `s^2 = 1 - h^2` enters. -/
theorem R_3_9_zero (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h 3 9 = 0 := by
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [R_3_9 h h0 h1]
  simp only [inv3_013 h0 h1, inv1_013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem R_6_12_zero (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : R096 h 6 12 = 0 := by
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [R_6_12 h h0 h1]
  simp only [inv3_013 h0 h1, inv1_013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

/-! ### The exact scaled shifted blocks  `h^2 s^2 (M + 2G)` -/

theorem ST00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 0 0 + 2 * G013 0 0) = 2 * (sq096 h) ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MT00 h, R_3_3 h h0 h1, Gv00]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem ST01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 0 1 + 2 * G013 0 1) = 0 := by
  rw [MT01 h, R_3_9_zero h h0 h1, Gv01]; ring

theorem ST02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 0 2 + 2 * G013 0 2) = (-1 : ℝ) * 4 * h ^ 3 * (sq096 h) ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MT02 h, R_3_17 h h0 h1, R_3_19 h h0 h1, Gv02]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem ST10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 1 0 + 2 * G013 1 0) = 0 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MT10 h, R_9_3 h h0 h1, Gv10]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem ST11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 1 1 + 2 * G013 1 1) = 2 - h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MT11 h, R_9_9 h h0 h1, Gv11]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem ST12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 1 2 + 2 * G013 1 2) = 4 * (sq096 h) ^ 3 * (1 + h ^ 2) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MT12 h, R_9_17 h h0 h1, R_9_19 h h0 h1, Gv12]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem ST20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 2 0 + 2 * G013 2 0) = (-1 : ℝ) * 4 * h ^ 3 * (sq096 h) ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MT20 h, R_17_3 h h0 h1, R_19_3 h h0 h1, Gv20]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem ST21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 2 1 + 2 * G013 2 1) = 4 * (sq096 h) ^ 3 * (1 + h ^ 2) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MT21 h, R_17_9 h h0 h1, R_19_9 h h0 h1, Gv21]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem ST22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 2 2 + 2 * G013 2 2) = 4 * (sq096 h) ^ 2 * (2 + h ^ 2) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MT22 h, R_17_17 h h0 h1, R_17_19 h h0 h1, R_19_17 h h0 h1, R_19_19 h h0 h1, Gv22]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem SP00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 0 0 + 2 * G013 0 0) = 2 * (sq096 h) ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MP00 h, R_6_6 h h0 h1, Gv00]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem SP01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 0 1 + 2 * G013 0 1) = 0 := by
  rw [MP01 h, R_6_12_zero h h0 h1, Gv01]; ring

theorem SP02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 0 2 + 2 * G013 0 2) = (1 : ℝ) * 4 * h ^ 3 * (sq096 h) ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MP02 h, R_6_16 h h0 h1, R_6_20 h h0 h1, Gv02]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem SP10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 1 0 + 2 * G013 1 0) = 0 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MP10 h, R_12_6 h h0 h1, Gv10]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem SP11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 1 1 + 2 * G013 1 1) = 2 - h ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MP11 h, R_12_12 h h0 h1, Gv11]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem SP12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 1 2 + 2 * G013 1 2) = 4 * (sq096 h) ^ 3 * (1 + h ^ 2) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MP12 h, R_12_16 h h0 h1, R_12_20 h h0 h1, Gv12]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem SP20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 2 0 + 2 * G013 2 0) = (1 : ℝ) * 4 * h ^ 3 * (sq096 h) ^ 2 := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MP20 h, R_16_6 h h0 h1, R_20_6 h h0 h1, Gv20]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem SP21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 2 1 + 2 * G013 2 1) = 4 * (sq096 h) ^ 3 * (1 + h ^ 2) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MP21 h, R_16_12 h h0 h1, R_20_12 h h0 h1, Gv21]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

theorem SP22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 2 2 + 2 * G013 2 2) = 4 * (sq096 h) ^ 2 * (2 + h ^ 2) := by
  have hh : h ≠ 0 := ne_of_gt h0
  have hsne := sne013 h0 h1
  have hq := one_sub_ne013 h0 h1
  rw [MP22 h, R_16_16 h h0 h1, R_16_20 h h0 h1, R_20_16 h h0 h1, R_20_20 h h0 h1, Gv22]
  try simp only [inv3_013 h0 h1, inv1_013 h0 h1, cube013 h0 h1, s_sq013 h0 h1]
  first
    | (field_simp; ring)
    | field_simp
    | ring

/-! ### The exact sum-of-squares identity (abstract, division-free) -/

/-- Division-free SOS certificate.  `e` carries the `±` of the partner congruence. -/
theorem sos_alg013 (h s e y0 y1 y2 : ℝ) (hcurve : s ^ 2 = 1 - h ^ 2) (he : e ^ 2 = 1) :
    (2 - h ^ 2) *
      (y0 ^ 2 * (2 * s ^ 2) + y1 ^ 2 * (2 - h ^ 2) + y2 ^ 2 * (4 * s ^ 2 * (2 + h ^ 2))
        + 2 * y0 * y1 * 0 + 2 * y0 * y2 * (e * 4 * h ^ 3 * s ^ 2)
        + 2 * y1 * y2 * (4 * s ^ 3 * (1 + h ^ 2)))
      = 2 * s ^ 2 * (2 - h ^ 2) * (y0 + e * 2 * h ^ 3 * y2) ^ 2
        + ((2 - h ^ 2) * y1 + 4 * s ^ 3 * (1 + h ^ 2) * y2) ^ 2
        + 4 * s ^ 2 * h ^ 4 * (7 - 4 * h ^ 2 - 2 * h ^ 4) * y2 ^ 2 := by
  linear_combination ((-16)*s^2*y2^2 + (-16)*s^4*y2^2 + (-16)*h^2*s^2*y2^2 + (-32)*h^2*s^4*y2^2 + (16)*h^4*s^2*y2^2 + (-16)*h^4*s^4*y2^2 + (16)*h^6*y2^2 + (-16)*h^6*y2^2*e^2 + (16)*h^6*s^2*y2^2 + (-8)*h^8*y2^2 + (8)*h^8*y2^2*e^2) * hcurve + ((-16)*h^6*y2^2 + (24)*h^8*y2^2 + (-8)*h^10*y2^2) * he

/-- Scaled expansion of the literal double `Fin 3` sum for the T block. -/
theorem QscaledT (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 3 → ℝ) :
    h ^ 2 * (sq096 h) ^ 2 * Q013 (fun a b => Mres colT h a b + 2 * G013 a b) y
      = (y 0) ^ 2 * (2 * (sq096 h) ^ 2) + (y 1) ^ 2 * (2 - h ^ 2)
        + (y 2) ^ 2 * (4 * (sq096 h) ^ 2 * (2 + h ^ 2))
        + 2 * (y 0) * (y 1) * 0
        + 2 * (y 0) * (y 2) * ((-1 : ℝ) * 4 * h ^ 3 * (sq096 h) ^ 2)
        + 2 * (y 1) * (y 2) * (4 * (sq096 h) ^ 3 * (1 + h ^ 2)) := by
  simp only [Q013, Fin.sum_univ_three]
  linear_combination (y 0 * y 0) * ST00 h h0 h1 + (y 0 * y 1) * ST01 h h0 h1
    + (y 0 * y 2) * ST02 h h0 h1 + (y 1 * y 0) * ST10 h h0 h1
    + (y 1 * y 1) * ST11 h h0 h1 + (y 1 * y 2) * ST12 h h0 h1
    + (y 2 * y 0) * ST20 h h0 h1 + (y 2 * y 1) * ST21 h h0 h1
    + (y 2 * y 2) * ST22 h h0 h1

/-- **Universal sign for the block `T = (e3, e9, e17 - e19)`.**
For every real `0 < h < 1` and every `y : Fin 3 -> R`,
`y^T (T^T R096(h) T + 2G) y >= 0`, with `G = diag(1,1,2)` and the ACTUAL
derivative-defined `R096`.  No profile, table-equality, Gram, endpoint,
integrability or energy premise. -/
theorem familyII_T_nonneg013 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 3 → ℝ) :
    0 ≤ Q013 (fun a b => Mres colT h a b + 2 * G013 a b) y := by
  have hs := s_sq013 h0 h1
  have hsp := s_pos013 h0 h1
  have h2 : (0 : ℝ) < 2 - h ^ 2 := by nlinarith
  have h7 : (0 : ℝ) < 7 - 4 * h ^ 2 - 2 * h ^ 4 := by nlinarith
  have hc : (0 : ℝ) < (2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2) :=
    mul_pos h2 (mul_pos (pow_pos h0 2) (pow_pos hsp 2))
  have key := sos_alg013 h (sq096 h) (-1 : ℝ) (y 0) (y 1) (y 2) hs (by norm_num)
  rw [← QscaledT h h0 h1 y] at key
  have t1 : (0 : ℝ) ≤ 2 * (sq096 h) ^ 2 * (2 - h ^ 2) * ((y 0) + (-1 : ℝ) * 2 * h ^ 3 * (y 2)) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) h2.le) (sq_nonneg _)
  have t2 : (0 : ℝ) ≤ ((2 - h ^ 2) * (y 1) + 4 * (sq096 h) ^ 3 * (1 + h ^ 2) * (y 2)) ^ 2 :=
    sq_nonneg _
  have t3 : (0 : ℝ) ≤ 4 * (sq096 h) ^ 2 * h ^ 4 * (7 - 4 * h ^ 2 - 2 * h ^ 4) * (y 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) h7.le) (sq_nonneg _)
  have key2 : (0 : ℝ) ≤ ((2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2))
      * Q013 (fun a b => Mres colT h a b + 2 * G013 a b) y := by
    have e1 : ((2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2))
        * Q013 (fun a b => Mres colT h a b + 2 * G013 a b) y
        = (2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2
            * Q013 (fun a b => Mres colT h a b + 2 * G013 a b) y) := by ring
    rw [e1, key]; linarith
  by_contra hcon
  push_neg at hcon
  nlinarith [key2, hc, hcon]

/-- Scaled expansion of the literal double `Fin 3` sum for the T' block. -/
theorem QscaledP (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 3 → ℝ) :
    h ^ 2 * (sq096 h) ^ 2 * Q013 (fun a b => Mres colTp h a b + 2 * G013 a b) y
      = (y 0) ^ 2 * (2 * (sq096 h) ^ 2) + (y 1) ^ 2 * (2 - h ^ 2)
        + (y 2) ^ 2 * (4 * (sq096 h) ^ 2 * (2 + h ^ 2))
        + 2 * (y 0) * (y 1) * 0
        + 2 * (y 0) * (y 2) * ((1 : ℝ) * 4 * h ^ 3 * (sq096 h) ^ 2)
        + 2 * (y 1) * (y 2) * (4 * (sq096 h) ^ 3 * (1 + h ^ 2)) := by
  simp only [Q013, Fin.sum_univ_three]
  linear_combination (y 0 * y 0) * SP00 h h0 h1 + (y 0 * y 1) * SP01 h h0 h1
    + (y 0 * y 2) * SP02 h h0 h1 + (y 1 * y 0) * SP10 h h0 h1
    + (y 1 * y 1) * SP11 h h0 h1 + (y 1 * y 2) * SP12 h h0 h1
    + (y 2 * y 0) * SP20 h h0 h1 + (y 2 * y 1) * SP21 h h0 h1
    + (y 2 * y 2) * SP22 h h0 h1

/-- **Universal sign for the block `T' = (e6, e12, e16 + e20)`.**
For every real `0 < h < 1` and every `y : Fin 3 -> R`,
`y^T (T^T R096(h) T + 2G) y >= 0`, with `G = diag(1,1,2)` and the ACTUAL
derivative-defined `R096`.  No profile, table-equality, Gram, endpoint,
integrability or energy premise. -/
theorem familyII_Tp_nonneg013 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 3 → ℝ) :
    0 ≤ Q013 (fun a b => Mres colTp h a b + 2 * G013 a b) y := by
  have hs := s_sq013 h0 h1
  have hsp := s_pos013 h0 h1
  have h2 : (0 : ℝ) < 2 - h ^ 2 := by nlinarith
  have h7 : (0 : ℝ) < 7 - 4 * h ^ 2 - 2 * h ^ 4 := by nlinarith
  have hc : (0 : ℝ) < (2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2) :=
    mul_pos h2 (mul_pos (pow_pos h0 2) (pow_pos hsp 2))
  have key := sos_alg013 h (sq096 h) (1 : ℝ) (y 0) (y 1) (y 2) hs (by norm_num)
  rw [← QscaledP h h0 h1 y] at key
  have t1 : (0 : ℝ) ≤ 2 * (sq096 h) ^ 2 * (2 - h ^ 2) * ((y 0) + (1 : ℝ) * 2 * h ^ 3 * (y 2)) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) h2.le) (sq_nonneg _)
  have t2 : (0 : ℝ) ≤ ((2 - h ^ 2) * (y 1) + 4 * (sq096 h) ^ 3 * (1 + h ^ 2) * (y 2)) ^ 2 :=
    sq_nonneg _
  have t3 : (0 : ℝ) ≤ 4 * (sq096 h) ^ 2 * h ^ 4 * (7 - 4 * h ^ 2 - 2 * h ^ 4) * (y 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) h7.le) (sq_nonneg _)
  have key2 : (0 : ℝ) ≤ ((2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2))
      * Q013 (fun a b => Mres colTp h a b + 2 * G013 a b) y := by
    have e1 : ((2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2))
        * Q013 (fun a b => Mres colTp h a b + 2 * G013 a b) y
        = (2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2
            * Q013 (fun a b => Mres colTp h a b + 2 * G013 a b) y) := by ring
    rw [e1, key]; linarith
  by_contra hcon
  push_neg at hcon
  nlinarith [key2, hc, hcon]

/-! ### The signed partner congruence  `D = diag(-1,1,1)` -/

noncomputable def D013 : Fin 3 → ℝ := fun a => if a = 0 then -1 else 1

theorem Dv0 : D013 0 = -1 := by norm_num (config := { decide := true }) [D013]
theorem Dv1 : D013 1 = 1 := by norm_num (config := { decide := true }) [D013]
theorem Dv2 : D013 2 = 1 := by norm_num (config := { decide := true }) [D013]

theorem DGDv00 : D013 0 * G013 0 0 * D013 0 = G013 0 0 := by
  rw [Dv0, Gv00]; ring

theorem DGDv01 : D013 0 * G013 0 1 * D013 1 = G013 0 1 := by
  rw [Dv0, Dv1, Gv01]; ring

theorem DGDv02 : D013 0 * G013 0 2 * D013 2 = G013 0 2 := by
  rw [Dv0, Dv2, Gv02]; ring

theorem DGDv10 : D013 1 * G013 1 0 * D013 0 = G013 1 0 := by
  rw [Dv1, Dv0, Gv10]; ring

theorem DGDv11 : D013 1 * G013 1 1 * D013 1 = G013 1 1 := by
  rw [Dv1, Gv11]; ring

theorem DGDv12 : D013 1 * G013 1 2 * D013 2 = G013 1 2 := by
  rw [Dv1, Dv2, Gv12]; ring

theorem DGDv20 : D013 2 * G013 2 0 * D013 0 = G013 2 0 := by
  rw [Dv2, Dv0, Gv20]; ring

theorem DGDv21 : D013 2 * G013 2 1 * D013 1 = G013 2 1 := by
  rw [Dv2, Dv1, Gv21]; ring

theorem DGDv22 : D013 2 * G013 2 2 * D013 2 = G013 2 2 := by
  rw [Dv2, Gv22]; ring

/-- `D G D = G` for `D = diag(-1,1,1)`. -/
theorem DGD013 (a b : Fin 3) : D013 a * G013 a b * D013 b = G013 a b := by
  fin_cases a <;> fin_cases b <;> first | exact DGDv00 | exact DGDv01 | exact DGDv02 | exact DGDv10 | exact DGDv11 | exact DGDv12 | exact DGDv20 | exact DGDv21 | exact DGDv22

theorem CGv00 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 0 0 + 2 * G013 0 0)
      = D013 0 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 0 0 + 2 * G013 0 0)) * D013 0 := by
  rw [SP00 h h0 h1, ST00 h h0 h1, Dv0]; ring

theorem CGv01 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 0 1 + 2 * G013 0 1)
      = D013 0 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 0 1 + 2 * G013 0 1)) * D013 1 := by
  rw [SP01 h h0 h1, ST01 h h0 h1, Dv0, Dv1]; ring

theorem CGv02 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 0 2 + 2 * G013 0 2)
      = D013 0 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 0 2 + 2 * G013 0 2)) * D013 2 := by
  rw [SP02 h h0 h1, ST02 h h0 h1, Dv0, Dv2]; ring

theorem CGv10 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 1 0 + 2 * G013 1 0)
      = D013 1 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 1 0 + 2 * G013 1 0)) * D013 0 := by
  rw [SP10 h h0 h1, ST10 h h0 h1, Dv1, Dv0]; ring

theorem CGv11 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 1 1 + 2 * G013 1 1)
      = D013 1 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 1 1 + 2 * G013 1 1)) * D013 1 := by
  rw [SP11 h h0 h1, ST11 h h0 h1, Dv1]; ring

theorem CGv12 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 1 2 + 2 * G013 1 2)
      = D013 1 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 1 2 + 2 * G013 1 2)) * D013 2 := by
  rw [SP12 h h0 h1, ST12 h h0 h1, Dv1, Dv2]; ring

theorem CGv20 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 2 0 + 2 * G013 2 0)
      = D013 2 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 2 0 + 2 * G013 2 0)) * D013 0 := by
  rw [SP20 h h0 h1, ST20 h h0 h1, Dv2, Dv0]; ring

theorem CGv21 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 2 1 + 2 * G013 2 1)
      = D013 2 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 2 1 + 2 * G013 2 1)) * D013 1 := by
  rw [SP21 h h0 h1, ST21 h h0 h1, Dv2, Dv1]; ring

theorem CGv22 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h 2 2 + 2 * G013 2 2)
      = D013 2 * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h 2 2 + 2 * G013 2 2)) * D013 2 := by
  rw [SP22 h h0 h1, ST22 h h0 h1, Dv2]; ring

/-- **Signed partner congruence.**  The two family-II blocks are NOT identical:
the partner is the `D = diag(-1,1,1)` congruence of the first. -/
theorem familyII_congruence013 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (a b : Fin 3) :
    h ^ 2 * (sq096 h) ^ 2 * (Mres colTp h a b + 2 * G013 a b)
      = D013 a * (h ^ 2 * (sq096 h) ^ 2 * (Mres colT h a b + 2 * G013 a b)) * D013 b := by
  fin_cases a <;> fin_cases b <;> first | exact CGv00 h h0 h1 | exact CGv01 h h0 h1 | exact CGv02 h h0 h1 | exact CGv10 h h0 h1 | exact CGv11 h h0 h1 | exact CGv12 h h0 h1 | exact CGv20 h h0 h1 | exact CGv21 h h0 h1 | exact CGv22 h h0 h1

/-! ### Fixture arithmetic, identity-Gram control object and the flipped columns -/

theorem sq096_three_fifths : sq096 (3 / 5 : ℝ) = 4 / 5 := by
  have hx : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
  rw [sq096, hx, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4 / 5)]

noncomputable def yfix013 : Fin 3 → ℝ := fun i => if i = 0 then 0 else if i = 1 then -2 else 1

theorem yf0 : yfix013 0 = 0 := by norm_num (config := { decide := true }) [yfix013]
theorem yf1 : yfix013 1 = -2 := by norm_num (config := { decide := true }) [yfix013]
theorem yf2 : yfix013 2 = 1 := by norm_num (config := { decide := true }) [yfix013]

theorem Qsplit013 (A B : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → ℝ) :
    Q013 (fun a b => A a b + B a b) y = Q013 A y + Q013 B y := by
  simp only [Q013, Fin.sum_univ_three]; ring

theorem QG013 (y : Fin 3 → ℝ) :
    Q013 (fun a b => 2 * G013 a b) y = 2 * ((y 0) ^ 2 + (y 1) ^ 2 + 2 * (y 2) ^ 2) := by
  simp only [Q013, Fin.sum_univ_three, Gv00, Gv01, Gv02, Gv10, Gv11, Gv12, Gv20, Gv21, Gv22]
  ring

/-- **Shifted fixture.**  `h = 3/5`, `y = (0,-2,1)` : the shifted form is `1141/180 > 0`. -/
theorem fixture_shifted013 :
    Q013 (fun a b => Mres colT (3 / 5 : ℝ) a b + 2 * G013 a b) yfix013 = 1141 / 180 := by
  have h0 : (0:ℝ) < 3 / 5 := by norm_num
  have h1 : (3 / 5 : ℝ) < 1 := by norm_num
  have hq := QscaledT (3 / 5 : ℝ) h0 h1 yfix013
  rw [sq096_three_fifths, yf0, yf1, yf2] at hq
  norm_num at hq
  linarith

/-- **Raw fixture.**  The UNSHIFTED family-II block really is negative at a finite vector:
`-1019/180 < 0`.  This is a finite-vector statement, not an admitted physical field. -/
theorem fixture_raw013 :
    Q013 (fun a b => Mres colT (3 / 5 : ℝ) a b) yfix013 = -1019 / 180 := by
  have hsp := Qsplit013 (fun a b => Mres colT (3 / 5 : ℝ) a b) (fun a b => 2 * G013 a b) yfix013
  rw [fixture_shifted013] at hsp
  rw [QG013 yfix013, yf0, yf1, yf2] at hsp
  norm_num at hsp
  linarith

theorem fixture_raw_neg013 :
    Q013 (fun a b => Mres colT (3 / 5 : ℝ) a b) yfix013 < 0 := by
  rw [fixture_raw013]; norm_num

/-- The identity Gram, used ONLY as a control object. -/
noncomputable def I013 : Fin 3 → Fin 3 → ℝ := fun a b => if a = b then 1 else 0

theorem Iv00 : I013 0 0 = 1 := by norm_num (config := { decide := true }) [I013]
theorem Iv01 : I013 0 1 = 0 := by norm_num (config := { decide := true }) [I013]
theorem Iv02 : I013 0 2 = 0 := by norm_num (config := { decide := true }) [I013]
theorem Iv10 : I013 1 0 = 0 := by norm_num (config := { decide := true }) [I013]
theorem Iv11 : I013 1 1 = 1 := by norm_num (config := { decide := true }) [I013]
theorem Iv12 : I013 1 2 = 0 := by norm_num (config := { decide := true }) [I013]
theorem Iv20 : I013 2 0 = 0 := by norm_num (config := { decide := true }) [I013]
theorem Iv21 : I013 2 1 = 0 := by norm_num (config := { decide := true }) [I013]
theorem Iv22 : I013 2 2 = 1 := by norm_num (config := { decide := true }) [I013]

/-- **Control A (exact changed expression).**  Replacing `G = diag(1,1,2)` by the identity
changes the cleared quantity by exactly `-2 (2-h^2) h^2 s^2 (y 2)^2`. -/
theorem control_gram_change013 (h : ℝ) (y : Fin 3 → ℝ) :
    (2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2)
        * Q013 (fun a b => Mres colT h a b + 2 * I013 a b) y
      - (2 - h ^ 2) * (h ^ 2 * (sq096 h) ^ 2)
        * Q013 (fun a b => Mres colT h a b + 2 * G013 a b) y
      = -2 * (2 - h ^ 2) * h ^ 2 * (sq096 h) ^ 2 * (y 2) ^ 2 := by
  simp only [Q013, Fin.sum_univ_three, Gv00, Gv01, Gv02, Gv10, Gv11, Gv12, Gv20, Gv21, Gv22,
    Iv00, Iv01, Iv02, Iv10, Iv11, Iv12, Iv20, Iv21, Iv22]
  ring

/-- **Control A fires.**  At the fixture the change is the nonzero rational `-11808/15625`. -/
theorem control_gram_change_nonzero013 :
    (2 - (3 / 5 : ℝ) ^ 2) * ((3 / 5 : ℝ) ^ 2 * (sq096 (3 / 5 : ℝ)) ^ 2)
        * Q013 (fun a b => Mres colT (3 / 5 : ℝ) a b + 2 * I013 a b) yfix013
      - (2 - (3 / 5 : ℝ) ^ 2) * ((3 / 5 : ℝ) ^ 2 * (sq096 (3 / 5 : ℝ)) ^ 2)
        * Q013 (fun a b => Mres colT (3 / 5 : ℝ) a b + 2 * G013 a b) yfix013
      = -11808 / 15625 := by
  rw [control_gram_change013, sq096_three_fifths, yf2]; norm_num

/-- **Control D.**  The doubled coordinate really has Gram `2`, not `1`. -/
theorem control_gram_two013 : (∑ i : Fin 24, colT 2 i * colT 2 i) ≠ 1 := by
  rw [gT22, Gv22]; norm_num

theorem control_gram_two_p013 : (∑ i : Fin 24, colTp 2 i * colTp 2 i) ≠ 1 := by
  rw [gTp22, Gv22]; norm_num

/-! ### Column-flip controls: `e19 -> +e19` and `e20 -> -e20` -/

noncomputable def colTflip : Fin 3 → Fin 24 → ℝ :=
  ![ fun i => if i = 3 then 1 else 0,
     fun i => if i = 9 then 1 else 0,
     fun i => (if i = 17 then 1 else 0) + (if i = 19 then 1 else 0) ]

noncomputable def colTpflip : Fin 3 → Fin 24 → ℝ :=
  ![ fun i => if i = 6 then 1 else 0,
     fun i => if i = 12 then 1 else 0,
     fun i => (if i = 16 then 1 else 0) - (if i = 20 then 1 else 0) ]

theorem colTflip0 (i : Fin 24) : colTflip 0 i = if i = 3 then 1 else 0 := rfl
theorem colTflip2 (i : Fin 24) :
    colTflip 2 i = (if i = 17 then 1 else 0) + (if i = 19 then 1 else 0) := rfl
theorem colTpflip0 (i : Fin 24) : colTpflip 0 i = if i = 6 then 1 else 0 := rfl
theorem colTpflip2 (i : Fin 24) :
    colTpflip 2 i = (if i = 16 then 1 else 0) - (if i = 20 then 1 else 0) := rfl

theorem lsumTflip0 (f : Fin 24 → ℝ) : (∑ i : Fin 24, colTflip 0 i * f i) = f 3 := by
  simp [colTflip0, ite_mul]
theorem rsumTflip2 (f : Fin 24 → ℝ) :
    (∑ j : Fin 24, f j * colTflip 2 j) = f 17 + f 19 := by
  simp [colTflip2, mul_add, mul_ite, Finset.sum_add_distrib]
theorem lsumTpflip0 (f : Fin 24 → ℝ) : (∑ i : Fin 24, colTpflip 0 i * f i) = f 6 := by
  simp [colTpflip0, ite_mul]
theorem rsumTpflip2 (f : Fin 24 → ℝ) :
    (∑ j : Fin 24, f j * colTpflip 2 j) = f 16 - f 20 := by
  simp [colTpflip2, mul_sub, mul_ite, Finset.sum_sub_distrib]

theorem MTflip02 (h : ℝ) : Mres colTflip h 0 2 = R096 h 3 17 + R096 h 3 19 := by
  rw [Mres_val]; simp only [rsumTflip2]; exact lsumTflip0 _
theorem MTpflip02 (h : ℝ) : Mres colTpflip h 0 2 = R096 h 6 16 - R096 h 6 20 := by
  rw [Mres_val]; simp only [rsumTpflip2]; exact lsumTpflip0 _

/-- **Control C (e19 flip fires, with a nonzero fixture value).**  First-to-third entry
difference `12/5` at `h = 3/5`, matching the independently recomputed 012 review fixture. -/
theorem control_flip_e19_013 :
    Mres colTflip (3 / 5 : ℝ) 0 2 - Mres colT (3 / 5 : ℝ) 0 2 = 12 / 5 := by
  have h0 : (0:ℝ) < 3 / 5 := by norm_num
  have h1 : (3 / 5 : ℝ) < 1 := by norm_num
  rw [MTflip02, MT02, R_3_17 (3 / 5 : ℝ) h0 h1, R_3_19 (3 / 5 : ℝ) h0 h1]
  norm_num

/-- **Control C' (e20 flip fires).**  First-to-third entry difference `-12/5`. -/
theorem control_flip_e20_013 :
    Mres colTpflip (3 / 5 : ℝ) 0 2 - Mres colTp (3 / 5 : ℝ) 0 2 = -12 / 5 := by
  have h0 : (0:ℝ) < 3 / 5 := by norm_num
  have h1 : (3 / 5 : ℝ) < 1 := by norm_num
  rw [MTpflip02, MP02, R_6_16 (3 / 5 : ℝ) h0 h1, R_6_20 (3 / 5 : ℝ) h0 h1]
  norm_num

end

end KWZeroFamilyII013
