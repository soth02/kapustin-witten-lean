import CPhysZeroFixedCorrection169
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroFixedCorrection169Application
open KWCPhys363
noncomputable def fixedH1 : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
  ![![CPhysZeroCorrectionBlock1PoleDivisibility165.h00, 0, 0, 0],
        ![0, (Polynomial.C (31/256 : ℝ) + Polynomial.X * (Polynomial.C (11/128 : ℝ) + Polynomial.X * (Polynomial.C (-1517/128 : ℝ) + Polynomial.X * (Polynomial.C (559/16 : ℝ) + Polynomial.X * (Polynomial.C (-3987/256 : ℝ) + Polynomial.X * (Polynomial.C (-8047/256 : ℝ) + Polynomial.X * (Polynomial.C (1355/128 : ℝ) + Polynomial.X * (Polynomial.C (1813/64 : ℝ) + Polynomial.X * (Polynomial.C (-1981/128 : ℝ) + Polynomial.X * 0))))))))), 0, 0],
        ![0, 0, 0, 0], ![0, 0, 0, 0]]

noncomputable def blocks : Fin 8 → Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
  ![CPhysZeroCorrectionBlock0PoleDivisibility165.H0, fixedH1,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H, fixedH1,
        CPhysZeroCorrectionBlock7PoleDivisibility165.H7]

noncomputable def blockIndex : Fin 24 → Fin 8 :=
  ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3,
        4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7]

noncomputable def localIndex : Fin 24 → Fin 4 :=
  ![0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3,
        0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3]

noncomputable def polynomialMatrix : Matrix (Fin 24) (Fin 24) (Polynomial ℝ) :=
  fun i j => if blockIndex i = blockIndex j then blocks (blockIndex i) (localIndex i) (localIndex j) else 0

noncomputable def basis : Mat24 :=
  fun i j => CPhysZeroCertificateBasis163.colsR j i

noncomputable def gramInv : Mat24 :=
  Matrix.diagonal
      (fun i => (CPhysZeroCertificateBasis163.gammaR i)⁻¹)

noncomputable def heightChart : ℝ → ℝ :=
  fun u => u / (1 + s u)

noncomputable def evalMatrix : ℝ → Mat24 :=
  fun v i j => (polynomialMatrix i j).eval v

noncomputable def primeMatrix : ℝ → Mat24 :=
  fun v i j => (polynomialMatrix i j).derivative.eval v

noncomputable def fixedQ : ℝ → Mat24 :=
  fun u =>
      basis * gramInv * ((heightChart u)⁻¹ • evalMatrix (heightChart u)) *
        gramInv * basis.transpose

noncomputable def fixedQprime (h : ℝ) : Mat24 :=
  let t : ℝ := heightChart h
  let ρ : ℝ := 1 + t ^ 2
  let β : ℝ := 1 - t ^ 2
  basis * gramInv * ((ρ ^ 2 / (2 * β * t ^ 2)) •
        (t • primeMatrix t - evalMatrix t)) *
        gramInv * basis.transpose
theorem literal_fixed_Q_height_derivative_imported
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
  exact CPhysZeroFixedCorrection169.literal_fixed_Q_height_derivative h hh0 hh1

theorem fixed_family (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    (fixedQ h).transpose = fixedQ h ∧
    basis.transpose * fixedQ h * basis = (heightChart h)⁻¹ • evalMatrix (heightChart h) ∧
    (∀ i j : Fin 24, HasDerivAt (fun u : ℝ => fixedQ u i j) (fixedQprime h i j) h) := by
  exact CPhysZeroFixedCorrection169.literal_fixed_Q_height_derivative h hh0 hh1

theorem strict_fixture : (0 : ℝ) < 4/5 ∧ (4/5 : ℝ) < 1 := by norm_num

theorem chart_fixture : heightChart (4/5) = (1/2 : ℝ) := by
  have hs : s (4/5) = (3/5 : ℝ) := by
    unfold s
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num [p]) (by norm_num)).2
    norm_num [p]
  norm_num [heightChart, hs]

theorem chart_derivative_fixture :
    HasDerivAt heightChart (25/24 : ℝ) (4/5) := by
  have hd := CPhysZeroFixedCorrection169.theta_hasDerivAt (4/5) strict_fixture.1 strict_fixture.2
  change HasDerivAt heightChart
    ((1 + heightChart (4/5) ^ 2) ^ 2 / (2 * (1 - heightChart (4/5) ^ 2))) (4/5) at hd
  rw [chart_fixture] at hd
  norm_num at hd
  exact hd

theorem boundary_faces_excluded :
    ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) < 1) ∧ ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1) := by norm_num

theorem fixed_family_at_four_fifths :
    (fixedQ (4/5)).transpose = fixedQ (4/5) ∧
    basis.transpose * fixedQ (4/5) * basis = (2 : ℝ) • evalMatrix (1/2) ∧
    (∀ i j : Fin 24, HasDerivAt (fun u : ℝ => fixedQ u i j) (fixedQprime (4/5) i j) (4/5)) := by
  have hf := fixed_family (4/5) strict_fixture.1 strict_fixture.2
  rw [chart_fixture] at hf
  norm_num at hf
  exact hf

end CPhysZeroFixedCorrection169Application
