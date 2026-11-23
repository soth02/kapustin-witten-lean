import CPhysZeroCertificateBasis163
import CPhysZeroCorrectionBlock0PoleDivisibility165
import CPhysZeroCorrectionBlock1PoleDivisibility165
import CPhysZeroCorrectionBlock2PoleDivisibility165
import CPhysZeroCorrectionBlock3PoleDivisibility165
import CPhysZeroCorrectionBlock7PoleDivisibility165
import CPhysHalfAngleChart144
import CPhysCurrentCoefficientDerivative146
import Mathlib.Analysis.Calculus.Deriv.Polynomial
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroFixedCorrection169
open KWCPhys363

/-- The actual ordinary-height chart, with the positive square-root branch. -/
noncomputable def theta (u : ℝ) : ℝ := u / (1 + s u)

theorem theta_hasDerivAt (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    HasDerivAt theta ((1 + theta h ^ 2) ^ 2 / (2 * (1 - theta h ^ 2))) h := by
  obtain ⟨ht0, ht1, hinv⟩ := CPhysHalfAngleChart144.half_angle_inverse h hh0 hh1
  change 0 < theta h at ht0
  change theta h < 1 at ht1
  change 2 * theta h / (1 + theta h ^ 2) = h at hinv
  have hs : s h = (1 - theta h ^ 2) / (1 + theta h ^ 2) := by
    have hc := (CPhysHalfAngleChart144.half_angle_chart (theta h) ht0 ht1).2.2.2.1
    rw [hinv] at hc
    exact hc
  have hb : 0 < 1 - theta h ^ 2 := by nlinarith
  have hr : 0 < 1 + theta h ^ 2 := by positivity
  have hsn : s h ≠ 0 := by rw [hs]; positivity
  have hdn : 1 + s h ≠ 0 := by rw [hs]; positivity
  convert (hasDerivAt_id h).div
    ((CPhysCurrentCoefficientDerivative146.s_hasDerivAt h hh0 hh1).const_add 1) hdn using 1
  dsimp only [id_eq]
  generalize he : theta h = t at hinv hs hb hr ⊢
  rw [hs, ← hinv]
  field_simp [ne_of_gt hb, ne_of_gt hr]
  ring

theorem polynomial_quotient_hasDerivAt (P : Polynomial ℝ)
    (f : ℝ → ℝ) (d h : ℝ) (hf : HasDerivAt f d h) (hn : f h ≠ 0) :
    HasDerivAt (fun u => (f u)⁻¹ * P.eval (f u))
      (d / (f h ^ 2) * (f h * P.derivative.eval (f h) - P.eval (f h))) h := by
  convert ((P.hasDerivAt (f h)).comp h hf).div hf hn using 1
  · funext u
    dsimp only [Function.comp_apply]
    rw [div_eq_mul_inv, mul_comm]
  · dsimp only [Function.comp_apply]
    ring

/-- Constant left multiplication preserves attained entry derivatives. -/
theorem entry_left_hasDerivAt (A : Mat24) (F : ℝ → Mat24) (Fp : Mat24) (h : ℝ)
    (hf : ∀ i j, HasDerivAt (fun u => F u i j) (Fp i j) h) (i j : Fin 24) :
    HasDerivAt (fun u => (A * F u) i j) ((A * Fp) i j) h := by
  simpa only [Matrix.mul_apply] using
    (HasDerivAt.sum (u := Finset.univ) (fun k _ => (hf k j).const_mul (A i k)))

theorem entry_right_hasDerivAt (F : ℝ → Mat24) (Fp A : Mat24) (h : ℝ)
    (hf : ∀ i j, HasDerivAt (fun u => F u i j) (Fp i j) h) (i j : Fin 24) :
    HasDerivAt (fun u => (F u * A) i j) ((Fp * A) i j) h := by
  simpa only [Matrix.mul_apply] using
    (HasDerivAt.sum (u := Finset.univ) (fun k _ => (hf i k).mul_const (A k j)))

theorem symmetric_conjugation (A B D : Mat24) (hB : B.transpose = B)
    (hD : D.transpose = D) :
    (A * D * B * D * A.transpose).transpose = A * D * B * D * A.transpose := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB, hD, Matrix.mul_assoc]

theorem gram_reconstruction (O D B : Mat24) (gamma : Fin 24 → ℝ)
    (hg : O.transpose * O = Matrix.diagonal gamma)
    (hD : D = Matrix.diagonal (fun i => (gamma i)⁻¹))
    (hn : ∀ i, gamma i ≠ 0) :
    O.transpose * (O * D * B * D * O.transpose) * O = B := by
  have hleft : Matrix.diagonal gamma * D = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    rw [show (fun i => gamma i * (gamma i)⁻¹) = fun _ => (1 : ℝ) from
      funext fun i => mul_inv_cancel₀ (hn i), Matrix.diagonal_one]
  have hright : D * Matrix.diagonal gamma = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    rw [show (fun i => (gamma i)⁻¹ * gamma i) = fun _ => (1 : ℝ) from
      funext fun i => inv_mul_cancel₀ (hn i), Matrix.diagonal_one]
  calc
    _ = (O.transpose * O * D) * B * (D * (O.transpose * O)) := by
      simp only [Matrix.mul_assoc]
    _ = B := by rw [hg, hleft, hright, Matrix.one_mul, Matrix.mul_one]

theorem literal_fixed_Q_height_derivative
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let H1 : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![CPhysZeroCorrectionBlock1PoleDivisibility165.h00, 0, 0, 0],
        ![0, (Polynomial.C (31/256 : ℝ) + Polynomial.X * (Polynomial.C (11/128 : ℝ) + Polynomial.X * (Polynomial.C (-1517/128 : ℝ) + Polynomial.X * (Polynomial.C (559/16 : ℝ) + Polynomial.X * (Polynomial.C (-3987/256 : ℝ) + Polynomial.X * (Polynomial.C (-8047/256 : ℝ) + Polynomial.X * (Polynomial.C (1355/128 : ℝ) + Polynomial.X * (Polynomial.C (1813/64 : ℝ) + Polynomial.X * (Polynomial.C (-1981/128 : ℝ) + Polynomial.X * 0))))))))), 0, 0],
        ![0, 0, 0, 0], ![0, 0, 0, 0]];
    let Hs : Fin 8 → Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![CPhysZeroCorrectionBlock0PoleDivisibility165.H0, H1,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H, H1,
        CPhysZeroCorrectionBlock7PoleDivisibility165.H7];
    let b : Fin 24 → Fin 8 :=
      ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3,
        4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7];
    let l : Fin 24 → Fin 4 :=
      ![0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3,
        0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3];
    let Hp : Matrix (Fin 24) (Fin 24) (Polynomial ℝ) :=
      fun i j => if b i = b j then Hs (b i) (l i) (l j) else 0;
    let O : Mat24 := fun i j => CPhysZeroCertificateBasis163.colsR j i;
    let Γinv : Mat24 := Matrix.diagonal
      (fun i => (CPhysZeroCertificateBasis163.gammaR i)⁻¹);
    let θ : ℝ → ℝ := fun u => u / (1 + s u);
    let Heval : ℝ → Mat24 := fun v i j => (Hp i j).eval v;
    let Hprime : ℝ → Mat24 := fun v i j => (Hp i j).derivative.eval v;
    let Q : ℝ → Mat24 := fun u =>
      O * Γinv * ((θ u)⁻¹ • Heval (θ u)) *
        Γinv * O.transpose;
    let t : ℝ := θ h;
    let ρ : ℝ := 1 + t ^ 2;
    let β : ℝ := 1 - t ^ 2;
    let Qp : Mat24 :=
      O * Γinv * ((ρ ^ 2 / (2 * β * t ^ 2)) •
        (t • Hprime t - Heval t)) *
        Γinv * O.transpose;
    (Q h).transpose = Q h ∧
      O.transpose * Q h * O =
        t⁻¹ • Heval t ∧
      (∀ i j : Fin 24, HasDerivAt (fun u : ℝ => Q u i j) (Qp i j) h) := by
  intro H1 Hs b l Hp O D th Heval Hprime Q t rho beta Qp
  have hH1 : H1.transpose = H1 :=
    CPhysZeroCorrectionBlock1PoleDivisibility165.literal_H1_pole_divisibility.1
  have hHs : ∀ k : Fin 8, (Hs k).transpose = Hs k := by
    intro k
    fin_cases k
    · exact CPhysZeroCorrectionBlock0PoleDivisibility165.H0_symmetric
    · exact hH1
    · exact CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH_symmetric
    · exact CPhysZeroCorrectionBlock3PoleDivisibility165.H_symmetric
    · exact CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH_symmetric
    · exact CPhysZeroCorrectionBlock3PoleDivisibility165.H_symmetric
    · exact hH1
    · exact CPhysZeroCorrectionBlock7PoleDivisibility165.H7_symmetric
  have hHp : Hp.transpose = Hp := by
    apply Matrix.ext
    intro i j
    change (if b j = b i then Hs (b j) (l j) (l i) else 0) =
      (if b i = b j then Hs (b i) (l i) (l j) else 0)
    by_cases he : b i = b j
    · rw [if_pos he, if_pos he.symm, ← he]
      exact congrFun (congrFun (hHs (b i)) (l i)) (l j)
    · rw [if_neg he, if_neg (Ne.symm he)]
  have hE : (Heval t).transpose = Heval t := by
    ext i j
    exact congrArg (fun P : Polynomial ℝ => P.eval t)
      (congrFun (congrFun hHp i) j)
  have hD : D.transpose = D := by
    exact Matrix.diagonal_transpose _
  have hB : (t⁻¹ • Heval t).transpose = t⁻¹ • Heval t := by
    rw [Matrix.transpose_smul, hE]
  have hg : O.transpose * O = Matrix.diagonal CPhysZeroCertificateBasis163.gammaR :=
    CPhysZeroCertificateBasis163.literal_basis_gram.1
  have hn : ∀ i, CPhysZeroCertificateBasis163.gammaR i ≠ 0 := by
    intro i
    rw [CPhysZeroCertificateBasis163.gammaR_cast]
    exact Int.cast_ne_zero.mpr (CPhysZeroCertificateBasis163.gammaZ_ne i)
  refine ⟨symmetric_conjugation O (t⁻¹ • Heval t) D hB hD,
    gram_reconstruction O D (t⁻¹ • Heval t) _ hg rfl hn, ?_⟩
  have ht0 : 0 < t := (CPhysHalfAngleChart144.half_angle_inverse h hh0 hh1).1
  have dth : HasDerivAt th (rho ^ 2 / (2 * beta)) h := theta_hasDerivAt h hh0 hh1
  have dE : ∀ i j : Fin 24,
      HasDerivAt (fun u => ((th u)⁻¹ • Heval (th u)) i j)
        (((rho ^ 2 / (2 * beta * t ^ 2)) • (t • Hprime t - Heval t)) i j) h := by
    intro i j
    have hd := polynomial_quotient_hasDerivAt (Hp i j) th
      (rho ^ 2 / (2 * beta)) h dth (ne_of_gt ht0)
    convert hd using 1
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    change (rho ^ 2 / (2 * beta * t ^ 2)) *
      (t * (Hp i j).derivative.eval t - (Hp i j).eval t) =
      (rho ^ 2 / (2 * beta) / t ^ 2) *
      (t * (Hp i j).derivative.eval t - (Hp i j).eval t)
    ring
  exact entry_right_hasDerivAt _ _ O.transpose h
    (entry_right_hasDerivAt _ _ D h
      (entry_left_hasDerivAt (O * D) _ _ h dE))


end CPhysZeroFixedCorrection169
