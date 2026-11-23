import CPhysUnit557RawResidualExpansion240
import CPhysMeridianQuarticNormalForm237
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysUnit557Rows02_03Clearing272Bridge
open CPhysOutputHermitianSymmetries134 (lift)

/-! Route step 1 of plan h088/272/S57RB02_03: the strict half-angle chart, NWF homogeneity
litN h (s h) = d^-4 litN (2z) b, and the W scaling mu/(h^2 q^2) d^-4 = 9 d^20, with
d = 1+z^2, b = 1-z^2, h = 2z/d, mu = 4 z^2 k^2 d^18, k = 3+10z^2+3z^4. No data, no Cj. -/

/-- Strict half-angle chart (ported verbatim from accepted
work/parallel-kw/mw43-s16r02239-627-7a8485/src/CPhysTail016Row02Clearing237.lean:380). -/
theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 ∧
    s (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) / (1 + z ^ 2) ∧
    q (2 * z / (1 + z ^ 2)) = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hp : p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
    unfold p; field_simp; ring
  refine ⟨hp, ?_, ?_⟩
  · unfold s; rw [hp]
    apply Real.sqrt_sq
    have hb : 0 ≤ 1 - z ^ 2 := by nlinarith
    positivity
  · unfold q; field_simp; ring

/-- The chart point lies in the strict F57L range 0 < h < 1. -/
theorem chart_range (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    0 < 2 * z / (1 + z ^ 2) ∧ 2 * z / (1 + z ^ 2) < 1 := by
  have hd : (0 : ℝ) < 1 + z ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hd]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hz1)]

/-- NWF homogeneity at the chart: litN h (s h) = d^-4 litN (2z) b. -/
theorem litN_homog (z : ℝ) :
    ZPN209.litN (2 * z / (1 + z ^ 2)) ((1 - z ^ 2) / (1 + z ^ 2)) =
      ((1 + z ^ 2) ^ 4)⁻¹ • ZPN209.litN (2 * z) (1 - z ^ 2) := by
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  rw [CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form,
    CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- W scaling: mu (h^2 q(h)^2)^-1 d^-4 = 9 d^20 at the strict chart. -/
theorem w_scale (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) *
      (((2 * z / (1 + z ^ 2)) ^ 2 * (q (2 * z / (1 + z ^ 2))) ^ 2)⁻¹ *
        ((1 + z ^ 2) ^ 4)⁻¹) = 9 * (1 + z ^ 2) ^ 20 := by
  obtain ⟨-, -, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  rw [hq]
  field_simp
  ring

/-- Realification of a lifted real matrix commutes with real scaling, entrywise. -/
theorem rho_lift_smul (c : ℝ) (A : Mat24) (i j : Fin (24 + 24)) :
    Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (lift (c • A) r q).re)
          (fun q : Fin 24 => -(lift (c • A) r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (lift (c • A) r q).im)
          (fun q : Fin 24 => (lift (c • A) r q).re) j) i =
      c * Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (lift A r q).re)
          (fun q : Fin 24 => -(lift A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (lift A r q).im)
          (fun q : Fin 24 => (lift A r q).re) j) i := by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.addCases_left, Fin.addCases_right] <;>
    simp [lift, Matrix.map_apply, Matrix.smul_apply]

/-- W identification, entrywise: mu * ((h^2 q^2)^-1 * rho(lift(litN h (s h))) i j)
= 9 d^20 * rho(lift(litN (2z) b)) i j at the strict chart. -/
theorem w_identification (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24)) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) *
      (((h ^ 2 * (q h) ^ 2)⁻¹ • rho (lift (ZPN209.litN h (s h)))) i j) =
      9 * (1 + z ^ 2) ^ 20 * rho (lift (ZPN209.litN (2 * z) (1 - z ^ 2))) i j := by
  intro h rho
  obtain ⟨-, hs, -⟩ := chart z hz0 hz1
  have e1 : rho (lift (ZPN209.litN h (s h))) i j =
      ((1 + z ^ 2) ^ 4)⁻¹ * rho (lift (ZPN209.litN (2 * z) (1 - z ^ 2))) i j := by
    simp only [h, hs, litN_homog]
    exact rho_lift_smul _ _ i j
  rw [Matrix.smul_apply, smul_eq_mul, e1, ← w_scale z hz0 hz1]
  ring

/-- Cleared F57L expansion at the strict chart, for arbitrary Cj (the statement's telescope
from `let α` through `let H`, copied byte-for-byte from STATEMENT.lean lines 546-583). -/
theorem cleared_expansion (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24)) :
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) * H h i j =
      9 * (1 + z ^ 2) ^ 20 * rho (lift (ZPN209.litN (2 * z) (1 - z ^ 2))) i j +
      (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) *
        ((α • (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM +
          (2 : ℝ) • Λ + 1) +
        ((α / 4 - δ) / h ^ 2) • 1 +
        rho ((4 * Complex.I / (q h : ℂ)) •
          ((1 - Complex.I • Gc) * lift L) -
          (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) • (lift L * lift L)) +
        (2 - 4 * h ^ 2) • Corr h + (h * p h) • Corrp h -
        (h ^ 2) • (Λ * Corr h + Corr h * Λ) -
        (h ^ 2 * p h / α) • (Corr h * Corr h) :
          Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) i j) := by
  intro α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H h
  obtain ⟨h0, h1⟩ := chart_range z hz0 hz1
  have hF : H h =
      (h ^ 2 * (q h) ^ 2)⁻¹ • rho (lift (ZPN209.litN h (s h))) +
      α • (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM +
        (2 : ℝ) • Λ + 1) +
      ((α / 4 - δ) / h ^ 2) • 1 +
      rho ((4 * Complex.I / (q h : ℂ)) •
        ((1 - Complex.I • Gc) * lift L) -
        (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) • (lift L * lift L)) +
      (2 - 4 * h ^ 2) • Corr h + (h * p h) • Corrp h -
      (h ^ 2) • (Λ * Corr h + Corr h * Λ) -
      (h ^ 2 * p h / α) • (Corr h * Corr h) :=
    CPhysUnit557RawResidualExpansion240.literal_raw_unit557_residual_expansion Cj h h0 h1
  have hW : (4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18) *
      (((h ^ 2 * (q h) ^ 2)⁻¹ • rho (lift (ZPN209.litN h (s h)))) i j) =
      9 * (1 + z ^ 2) ^ 20 * rho (lift (ZPN209.litN (2 * z) (1 - z ^ 2))) i j :=
    w_identification z hz0 hz1 i j
  rw [hF]
  simp only [Matrix.add_apply, Matrix.sub_apply]
  linear_combination hW

end CPhysUnit557Rows02_03Clearing272Bridge
