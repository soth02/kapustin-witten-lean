import MWLitFibreSpectralProjectors149
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# GmOffDiagSym159: the literal corrected MW multiplier (planner unit gm/160/U159S)

Lean port of accepted Written 1211 SYM-L at the accepted 1208 fibre projectors `P149`
and the accepted 279 matrices `KWXprimeU0.M`, `KWXprimeU0.Acoord`.
The twenty exported definitions have exactly the local-let bodies of the planner target;
`literal_symbol159` keeps the target's full local-let header unchanged.
-/

set_option autoImplicit false
open scoped BigOperators

namespace GmOffDiagSym159

/-- The complex 24x24 matrices (reducible, so matrix instances are found). -/
abbrev M24 : Type := Matrix (Fin 24) (Fin 24) ℂ

noncomputable def cR : Matrix (Fin 24) (Fin 24) ℚ → M24 :=
  fun P => P.map (fun q => ((q : ℝ) : ℂ))

noncomputable def xi : (Fin 3 → ℤ) → Fin 3 → ℝ :=
  fun n j => Real.pi / 3 * (n j : ℝ)

noncomputable def lam : (Fin 3 → ℤ) → ℝ := fun n => Real.sqrt (∑ j : Fin 3, xi n j ^ 2)

noncomputable def Jc : Fin 3 → M24 :=
  fun j => cR ((KWXprimeU0.M 3).transpose * KWXprimeU0.M j.castSucc)

noncomputable def Hn : (Fin 3 → ℤ) → M24 :=
  fun n => (-Complex.I) • ∑ j : Fin 3, (xi n j : ℂ) • Jc j

noncomputable def Tn : (Fin 3 → ℤ) → M24 := fun n => (((lam n)⁻¹ : ℝ) : ℂ) • Hn n

noncomputable def Ec : ℤ → M24 := fun a => cR (MWLitFibreSpectralProjectors149.P149 a)

noncomputable def Ac : M24 := cR KWXprimeU0.Acoord

noncomputable def Rp : ℕ → ℝ → ℝ :=
  fun a v => if a = 1 then Real.sinh v else Real.cosh v - Real.sinh v / v

noncomputable def Rm : ℕ → ℝ → ℝ :=
  fun a v => if a = 1 then Real.cosh v - Real.sinh v / v
    else Real.sinh v - 3 * Real.cosh v / v + 3 * Real.sinh v / v ^ 2

noncomputable def Vp : ℕ → ℝ → ℝ :=
  fun a v => if a = 1 then Real.exp (-v) else (1 + 1 / v) * Real.exp (-v)

noncomputable def Vm : ℕ → ℝ → ℝ :=
  fun a v => if a = 1 then -(1 + 1 / v) * Real.exp (-v)
    else -(1 + 3 / v + 3 / v ^ 2) * Real.exp (-v)

noncomputable def qa : ℕ → ℝ → ℝ := fun a l => Vp a (4 * l) / Rp a (4 * l)

noncomputable def blk : (Fin 3 → ℤ) → ℕ → ℝ → ℝ → ℝ → ℝ → M24 :=
  fun n a kpp kpm kmp kmm =>
    (kpp : ℂ) • Ec (a : ℤ) + (kpm : ℂ) • (Ec (a : ℤ) * Tn n) +
      (kmp : ℂ) • (Tn n * Ec (a : ℤ)) + (kmm : ℂ) • Ec (-(a : ℤ))

noncomputable def kPlusBlk : (Fin 3 → ℤ) → ℕ → ℝ → ℝ → M24 :=
  fun n a y s =>
    let l := lam n
    let u := l * y
    let v := l * s
    let q := qa a l
    blk n a
      (Vp a u * Rm a v - Rp a u * Rm a v * q)
      (-(Vp a u * Rp a v) + Rp a u * Rp a v * q)
      (Vm a u * Rm a v - Rm a u * Rm a v * q)
      (-(Vm a u * Rp a v) + Rm a u * Rp a v * q)

noncomputable def kMinusBlk : (Fin 3 → ℤ) → ℕ → ℝ → ℝ → M24 :=
  fun n a y s =>
    let l := lam n
    let u := l * y
    let v := l * s
    let q := qa a l
    blk n a
      (Rp a u * Vm a v - Rp a u * Rm a v * q)
      (-(Rp a u * Vp a v) + Rp a u * Rp a v * q)
      (Rm a u * Vm a v - Rm a u * Rm a v * q)
      (-(Rm a u * Vp a v) + Rm a u * Rp a v * q)

noncomputable def kPlus : (Fin 3 → ℤ) → ℝ → ℝ → M24 :=
  fun n y s => if n = 0 then
    ((s / y : ℝ) : ℂ) • Ec (-1) + (((s / y) ^ 2 : ℝ) : ℂ) • Ec (-2)
  else kPlusBlk n 1 y s + kPlusBlk n 2 y s

noncomputable def kMinus : (Fin 3 → ℤ) → ℝ → ℝ → M24 :=
  fun n y s => if n = 0 then
    -(((y / s : ℝ) : ℂ) • Ec 1 + (((y / s) ^ 2 : ℝ) : ℂ) • Ec 2)
  else kMinusBlk n 1 y s + kMinusBlk n 2 y s

noncomputable def mult : Fin 5 → M24 → (Fin 3 → ℤ) → ℝ → M24 :=
  fun i K n y => if i = 0 then K
    else if i = 1 then (Complex.I * ((y * xi n 0 : ℝ) : ℂ)) • K
    else if i = 2 then (Complex.I * ((y * xi n 1 : ℝ) : ℂ)) • K
    else if i = 3 then (Complex.I * ((y * xi n 2 : ℝ) : ℂ)) • K
    else (Ac + (y : ℂ) • Hn n) * K

/-! ## The rational-to-complex entrywise cast -/

theorem cR_add (P Q : Matrix (Fin 24) (Fin 24) ℚ) : cR (P + Q) = cR P + cR Q :=
  Matrix.map_add _ (fun a b => by simp only [Rat.cast_add, Complex.ofReal_add]) P Q

theorem cR_one : cR 1 = 1 :=
  Matrix.map_one _ (by simp only [Rat.cast_zero, Complex.ofReal_zero])
    (by simp only [Rat.cast_one, Complex.ofReal_one])

/-- `P149_sum` transported through the cast. -/
theorem Ec_sum : Ec (-2) + (Ec (-1) + (Ec 1 + Ec 2)) = 1 := by
  have h := congrArg cR MWLitFibreSpectralProjectors149.P149_sum
  rw [cR_add, cR_add, cR_add, cR_one] at h
  exact h

/-! ## Clause 1: the zero-mode jump -/

theorem kPlus_zero (y s : ℝ) :
    kPlus 0 y s = ((s / y : ℝ) : ℂ) • Ec (-1) + (((s / y) ^ 2 : ℝ) : ℂ) • Ec (-2) :=
  if_pos rfl

theorem kMinus_zero (y s : ℝ) :
    kMinus 0 y s = -(((y / s : ℝ) : ℂ) • Ec 1 + (((y / s) ^ 2 : ℝ) : ℂ) • Ec 2) :=
  if_pos rfl

theorem jump159 : ∀ y : ℝ, 0 < y → kPlus 0 y y - kMinus 0 y y = 1 := by
  intro y hy
  have hyy : y / y = 1 := div_self (ne_of_gt hy)
  rw [kPlus_zero, kMinus_zero]
  simp only [hyy, one_pow, Complex.ofReal_one, one_smul, sub_neg_eq_add]
  rw [← Ec_sum]
  abel

/-! ## Clause 2: the positive upper-correction coefficient at e0 -/

theorem Vp_one (v : ℝ) : Vp 1 v = Real.exp (-v) := if_pos rfl

theorem Rp_one (v : ℝ) : Rp 1 v = Real.sinh v := if_pos rfl

theorem qa_one (l : ℝ) : qa 1 l = Real.exp (-(4 * l)) / Real.sinh (4 * l) := by
  show Vp 1 (4 * l) / Rp 1 (4 * l) = _
  rw [Vp_one, Rp_one]

theorem xi_e0_zero : xi (Pi.single (0 : Fin 3) (1 : ℤ)) 0 = Real.pi / 3 := by
  simp only [xi, Pi.single_eq_same, Int.cast_one, mul_one]

theorem lam_e0_pos : 0 < lam (Pi.single (0 : Fin 3) (1 : ℤ)) := by
  have hsum : 0 < ∑ j : Fin 3, xi (Pi.single (0 : Fin 3) (1 : ℤ)) j ^ 2 := by
    rw [Fin.sum_univ_three, xi_e0_zero]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (pow_pos (div_pos Real.pi_pos (by norm_num)) 2) (sq_nonneg _))
      (sq_nonneg _)
  exact Real.sqrt_pos.mpr hsum

theorem qa_pos159 : 0 < qa 1 (lam (Pi.single (0 : Fin 3) (1 : ℤ))) := by
  rw [qa_one]
  exact div_pos (Real.exp_pos _)
    (Real.sinh_pos_iff.mpr (mul_pos (by norm_num) lam_e0_pos))

/-! ## Clause 3: the nonzero branches -/

theorem branch159 : ∀ (n : Fin 3 → ℤ), n ≠ 0 → ∀ y s : ℝ,
    kPlus n y s = kPlusBlk n 1 y s + kPlusBlk n 2 y s ∧
    kMinus n y s = kMinusBlk n 1 y s + kMinusBlk n 2 y s :=
  fun _ hn _ _ => ⟨if_neg hn, if_neg hn⟩

/-! ## Clause 4: the five slot multipliers -/

theorem mult159 : ∀ (K : M24) (n : Fin 3 → ℤ) (y : ℝ),
    mult 0 K n y = K ∧
    mult 1 K n y = (Complex.I * ((y * xi n 0 : ℝ) : ℂ)) • K ∧
    mult 2 K n y = (Complex.I * ((y * xi n 1 : ℝ) : ℂ)) • K ∧
    mult 3 K n y = (Complex.I * ((y * xi n 2 : ℝ) : ℂ)) • K ∧
    mult 4 K n y = (Ac + (y : ℂ) • Hn n) * K := by
  intro K n y
  refine ⟨if_pos rfl, ?_, ?_, ?_, ?_⟩
  · exact (if_neg (by decide)).trans (if_pos rfl)
  · exact (if_neg (by decide)).trans ((if_neg (by decide)).trans (if_pos rfl))
  · exact (if_neg (by decide)).trans ((if_neg (by decide)).trans
      ((if_neg (by decide)).trans (if_pos rfl)))
  · exact (if_neg (by decide)).trans ((if_neg (by decide)).trans
      ((if_neg (by decide)).trans (if_neg (by decide))))

/-! ## The planner target, with its full local-let header unchanged -/

theorem literal_symbol159 :
    let M24 := Matrix (Fin 24) (Fin 24) ℂ
    let cR : Matrix (Fin 24) (Fin 24) ℚ → M24 :=
      fun P => P.map (fun q => ((q : ℝ) : ℂ))
    let xi : (Fin 3 → ℤ) → Fin 3 → ℝ :=
      fun n j => Real.pi / 3 * (n j : ℝ)
    let lam : (Fin 3 → ℤ) → ℝ := fun n => Real.sqrt (∑ j : Fin 3, xi n j ^ 2)
    let Jc : Fin 3 → M24 :=
      fun j => cR ((KWXprimeU0.M 3).transpose * KWXprimeU0.M j.castSucc)
    let Hn : (Fin 3 → ℤ) → M24 :=
      fun n => (-Complex.I) • ∑ j : Fin 3, (xi n j : ℂ) • Jc j
    let Tn : (Fin 3 → ℤ) → M24 := fun n => (((lam n)⁻¹ : ℝ) : ℂ) • Hn n
    let Ec : ℤ → M24 := fun a => cR (MWLitFibreSpectralProjectors149.P149 a)
    let Ac : M24 := cR KWXprimeU0.Acoord
    let Rp : ℕ → ℝ → ℝ :=
      fun a v => if a = 1 then Real.sinh v else Real.cosh v - Real.sinh v / v
    let Rm : ℕ → ℝ → ℝ :=
      fun a v => if a = 1 then Real.cosh v - Real.sinh v / v
        else Real.sinh v - 3 * Real.cosh v / v + 3 * Real.sinh v / v ^ 2
    let Vp : ℕ → ℝ → ℝ :=
      fun a v => if a = 1 then Real.exp (-v) else (1 + 1 / v) * Real.exp (-v)
    let Vm : ℕ → ℝ → ℝ :=
      fun a v => if a = 1 then -(1 + 1 / v) * Real.exp (-v)
        else -(1 + 3 / v + 3 / v ^ 2) * Real.exp (-v)
    let qa : ℕ → ℝ → ℝ := fun a l => Vp a (4 * l) / Rp a (4 * l)
    let blk : (Fin 3 → ℤ) → ℕ → ℝ → ℝ → ℝ → ℝ → M24 :=
      fun n a kpp kpm kmp kmm =>
        (kpp : ℂ) • Ec (a : ℤ) + (kpm : ℂ) • (Ec (a : ℤ) * Tn n) +
          (kmp : ℂ) • (Tn n * Ec (a : ℤ)) + (kmm : ℂ) • Ec (-(a : ℤ))
    let kPlusBlk : (Fin 3 → ℤ) → ℕ → ℝ → ℝ → M24 :=
      fun n a y s =>
        let l := lam n
        let u := l * y
        let v := l * s
        let q := qa a l
        blk n a
          (Vp a u * Rm a v - Rp a u * Rm a v * q)
          (-(Vp a u * Rp a v) + Rp a u * Rp a v * q)
          (Vm a u * Rm a v - Rm a u * Rm a v * q)
          (-(Vm a u * Rp a v) + Rm a u * Rp a v * q)
    let kMinusBlk : (Fin 3 → ℤ) → ℕ → ℝ → ℝ → M24 :=
      fun n a y s =>
        let l := lam n
        let u := l * y
        let v := l * s
        let q := qa a l
        blk n a
          (Rp a u * Vm a v - Rp a u * Rm a v * q)
          (-(Rp a u * Vp a v) + Rp a u * Rp a v * q)
          (Rm a u * Vm a v - Rm a u * Rm a v * q)
          (-(Rm a u * Vp a v) + Rm a u * Rp a v * q)
    let kPlus : (Fin 3 → ℤ) → ℝ → ℝ → M24 :=
      fun n y s => if n = 0 then
        ((s / y : ℝ) : ℂ) • Ec (-1) + (((s / y) ^ 2 : ℝ) : ℂ) • Ec (-2)
      else kPlusBlk n 1 y s + kPlusBlk n 2 y s
    let kMinus : (Fin 3 → ℤ) → ℝ → ℝ → M24 :=
      fun n y s => if n = 0 then
        -(((y / s : ℝ) : ℂ) • Ec 1 + (((y / s) ^ 2 : ℝ) : ℂ) • Ec 2)
      else kMinusBlk n 1 y s + kMinusBlk n 2 y s
    let mult : Fin 5 → M24 → (Fin 3 → ℤ) → ℝ → M24 :=
      fun i K n y => if i = 0 then K
        else if i = 1 then (Complex.I * ((y * xi n 0 : ℝ) : ℂ)) • K
        else if i = 2 then (Complex.I * ((y * xi n 1 : ℝ) : ℂ)) • K
        else if i = 3 then (Complex.I * ((y * xi n 2 : ℝ) : ℂ)) • K
        else (Ac + (y : ℂ) • Hn n) * K
    (∀ y : ℝ, 0 < y → kPlus 0 y y - kMinus 0 y y = 1) ∧
    0 < qa 1 (lam (Pi.single (0 : Fin 3) (1 : ℤ))) ∧
    (∀ (n : Fin 3 → ℤ), n ≠ 0 → ∀ y s : ℝ,
      kPlus n y s = kPlusBlk n 1 y s + kPlusBlk n 2 y s ∧
      kMinus n y s = kMinusBlk n 1 y s + kMinusBlk n 2 y s) ∧
    (∀ (K : M24) (n : Fin 3 → ℤ) (y : ℝ),
      mult 0 K n y = K ∧
      mult 1 K n y = (Complex.I * ((y * xi n 0 : ℝ) : ℂ)) • K ∧
      mult 2 K n y = (Complex.I * ((y * xi n 1 : ℝ) : ℂ)) • K ∧
      mult 3 K n y = (Complex.I * ((y * xi n 2 : ℝ) : ℂ)) • K ∧
      mult 4 K n y = (Ac + (y : ℂ) • Hn n) * K)
 :=
  ⟨jump159, qa_pos159, branch159, mult159⟩

end GmOffDiagSym159
