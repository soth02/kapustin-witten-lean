import CPhysUnit557Rows02_03Clearing272Bridge
import CPhysUnit557RawResidualExpansion240
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557PolynomialClearing275

/-- Scaling of each `Corr` basis power `(2 * h - 1) ^ l` by `d ^ 7` at `h = 2 * z / d`,
where `d = 1 + z ^ 2 > 0` and `e = 4 * z - d`. Never divides by `e`. -/
theorem corr_coeff_scale (z : ℝ) (l : Fin 8) :
    let d : ℝ := 1 + z ^ 2;
    let e : ℝ := 4 * z - d;
    let h : ℝ := 2 * z / d;
    (2 * h - 1) ^ l.val = (d ^ 7)⁻¹ * (e ^ l.val * d ^ (7 - l.val)) := by
  intro d e h
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  rcases l with ⟨l, hl⟩
  match l with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    dsimp only [d, e, h]; field_simp; try ring
  | l + 8 => omega

/-- Scaling of each `Corrp` basis term `2 * l * (2 * h - 1) ^ (l - 1)` by `d ^ 7` at `h = 2 * z / d`.
At `l = 0` the factor `2 * (l.val : ℝ)` vanishes on both sides; never divides by `e`. -/
theorem corrp_coeff_scale (z : ℝ) (l : Fin 8) :
    let d : ℝ := 1 + z ^ 2;
    let e : ℝ := 4 * z - d;
    let h : ℝ := 2 * z / d;
    2 * (l.val : ℝ) * (2 * h - 1) ^ (l.val - 1) =
      (d ^ 7)⁻¹ * (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) := by
  intro d e h
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  rcases l with ⟨l, hl⟩
  match l with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    dsimp only [d, e, h]; push_cast; field_simp; try ring
  | l + 8 => omega

/-- Eight-term matrix clearing `Corr (2 * z / d) = (d ^ 7)⁻¹ • A48` for arbitrary `Cj`. -/
theorem corr_eq
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (z : ℝ) :
    let d : ℝ := 1 + z ^ 2;
    let e : ℝ := 4 * z - d;
    let h : ℝ := 2 * z / d;
    (∑ l : Fin 8, ((2 * h - 1) ^ l.val) • Cj l) =
      (d ^ 7)⁻¹ • ∑ l : Fin 8, (e ^ l.val * d ^ (7 - l.val)) • Cj l := by
  intro d e h
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [smul_smul, ← corr_coeff_scale z l]

/-- Eight-term matrix clearing `Corrp (2 * z / d) = (d ^ 7)⁻¹ • B48` for arbitrary `Cj`. -/
theorem corrp_eq
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (z : ℝ) :
    let d : ℝ := 1 + z ^ 2;
    let e : ℝ := 4 * z - d;
    let h : ℝ := 2 * z / d;
    (∑ l : Fin 8, (2 * (l.val : ℝ) * (2 * h - 1) ^ (l.val - 1)) • Cj l) =
      (d ^ 7)⁻¹ • ∑ l : Fin 8, (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) • Cj l := by
  intro d e h
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [smul_smul, ← corrp_coeff_scale z l]

/-- Realification splitting of the two `L`-dependent terms via `rho_add_gen` and `rho_smul_gen`. -/
theorem rho_term_split
    (rho : Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hrho : ∀ (A : Matrix (Fin 24) (Fin 24) ℂ) (i j : Fin (24 + 24)), rho A i j =
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i)
    (qv pv : ℝ) (A E : Matrix (Fin 24) (Fin 24) ℂ) :
    rho ((4 * Complex.I / (qv : ℂ)) • A - (((4 * pv / qv ^ 2 : ℝ) : ℂ)) • E) =
      (4 / qv) • rho (Complex.I • A) - (4 * pv / qv ^ 2) • rho E := by
  have h1 : (4 * Complex.I / (qv : ℂ)) • A = (((4 / qv : ℝ) : ℂ)) • (Complex.I • A) := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  have h2 : -((((4 * pv / qv ^ 2 : ℝ) : ℂ)) • E) = (((-(4 * pv / qv ^ 2) : ℝ) : ℂ)) • E := by
    rw [Complex.ofReal_neg, neg_smul]
  rw [sub_eq_add_neg, h1, h2,
    CPhysUnit557RawResidualExpansion240.rho_add_gen rho hrho,
    CPhysUnit557RawResidualExpansion240.rho_smul_gen rho hrho,
    CPhysUnit557RawResidualExpansion240.rho_smul_gen rho hrho,
    neg_smul, ← sub_eq_add_neg]

/-- Strict-chart scalar clearing for the identity term `((α / 4 - δ) / h ^ 2) • 1`. -/
theorem scalar_one (z α δ : ℝ) (hz0 : 0 < z) :
    let d : ℝ := 1 + z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let h : ℝ := 2 * z / d;
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * ((α / 4 - δ) / h ^ 2) =
      (α / 4 - δ) * k ^ 2 * d ^ 20 := by
  intro d k h
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  dsimp only [d, k, h]
  field_simp
  ring

/-- Strict-chart scalar clearing for the linear `L` term `4 / q h`. -/
theorem scalar_mcL (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let d : ℝ := 1 + z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let h : ℝ := 2 * z / d;
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * (4 / q h) =
      48 * z ^ 2 * k * d ^ 20 := by
  intro d k h
  obtain ⟨-, -, hq⟩ := CPhysUnit557Rows02_03Clearing272Bridge.chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  dsimp only [d, k, h]
  rw [hq]
  field_simp
  ring

/-- Strict-chart scalar clearing for the quadratic `L ^ 2` term `4 * p h / (q h) ^ 2`. -/
theorem scalar_L2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let h : ℝ := 2 * z / d;
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * (4 * p h / (q h) ^ 2) =
      144 * z ^ 2 * b ^ 2 * d ^ 20 := by
  intro d b k h
  obtain ⟨hp, -, hq⟩ := CPhysUnit557Rows02_03Clearing272Bridge.chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  dsimp only [d, b, k, h]
  rw [hp, hq]
  field_simp
  ring

/-- Strict-chart scalar clearing for the `A48` coefficient `(2 - 4 * h ^ 2) * d ^ (-7)`. -/
theorem scalar_A48 (z : ℝ) :
    let d : ℝ := 1 + z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let h : ℝ := 2 * z / d;
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * ((2 - 4 * h ^ 2) * (d ^ 7)⁻¹) =
      4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2) := by
  intro d k h
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  dsimp only [d, k, h]
  field_simp
  ring

/-- Strict-chart scalar clearing for the `B48` coefficient `(h * p h) * d ^ (-7)`. -/
theorem scalar_B48 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let h : ℝ := 2 * z / d;
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * (h * p h * (d ^ 7)⁻¹) =
      8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8 := by
  intro d b k h
  obtain ⟨hp, -, -⟩ := CPhysUnit557Rows02_03Clearing272Bridge.chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  dsimp only [d, b, k, h]
  rw [hp]
  field_simp
  ring

/-- Strict-chart scalar clearing for the anticommutator coefficient `h ^ 2 * d ^ (-7)`. -/
theorem scalar_anti (z : ℝ) :
    let d : ℝ := 1 + z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let h : ℝ := 2 * z / d;
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * (h ^ 2 * (d ^ 7)⁻¹) =
      16 * z ^ 4 * k ^ 2 * d ^ 9 := by
  intro d k h
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  dsimp only [d, k, h]
  field_simp
  ring

/-- Strict-chart scalar clearing for the quadratic `A48 * A48` coefficient
`(h ^ 2 * p h / α) * d ^ (-14)`, where all powers of `d` cancel. -/
theorem scalar_sq (z α : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let h : ℝ := 2 * z / d;
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * ((h ^ 2 * p h / α) * ((d ^ 7)⁻¹ * (d ^ 7)⁻¹)) =
      16 * z ^ 4 * b ^ 2 * k ^ 2 / α := by
  intro d b k h
  obtain ⟨hp, -, -⟩ := CPhysUnit557Rows02_03Clearing272Bridge.chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have key : (4 * z ^ 2 * k ^ 2 * d ^ 18) * (h ^ 2 * p h * ((d ^ 7)⁻¹ * (d ^ 7)⁻¹)) =
      16 * z ^ 4 * b ^ 2 * k ^ 2 := by
    dsimp only [d, b, k, h]
    rw [hp]
    field_simp
    ring
  calc
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * ((h ^ 2 * p h / α) * ((d ^ 7)⁻¹ * (d ^ 7)⁻¹)) =
        (4 * z ^ 2 * k ^ 2 * d ^ 18) * (h ^ 2 * p h * ((d ^ 7)⁻¹ * (d ^ 7)⁻¹)) / α := by ring
    _ = 16 * z ^ 4 * b ^ 2 * k ^ 2 / α := by rw [key]

/-- Entrywise distribution of the clearing factor `μ` across the nine matrix blocks. -/
theorem matrix_clear_combine
    (M1 M2 M3 M4 M5 A48 B48 M8 M9 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (μ c1 α c3 c4 c5 c6 c7 c8 c9 d7i : ℝ) (i j : Fin (24 + 24)) :
    c1 * M1 i j +
      μ * ((α • M2 + c3 • M3 + (c4 • M4 - c5 • M5) +
        c6 • (d7i • A48) + c7 • (d7i • B48) -
        c8 • (d7i • M8) - c9 • ((d7i * d7i) • M9)) i j) =
    ((c1 • M1 + (μ * α) • M2 + (μ * c3) • M3 +
      (μ * c4) • M4 - (μ * c5) • M5 +
      (μ * (c6 * d7i)) • A48 + (μ * (c7 * d7i)) • B48 -
      (μ * (c8 * d7i)) • M8 - (μ * (c9 * (d7i * d7i))) • M9) :
        Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) i j := by
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem literal_unit557_polynomial_clearing
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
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
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let e : ℝ := 4 * z - d;
    let A48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ l : Fin 8, (e ^ l.val * d ^ (7 - l.val)) • Cj l;
    let B48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ l : Fin 8, (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) • Cj l;
    let Pclear : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      (9 * d ^ 20) • rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b)) +
      (4 * α * z ^ 2 * k ^ 2 * d ^ 18) •
        (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Λ + 1) +
      ((α / 4 - δ) * k ^ 2 * d ^ 20) • 1 +
      (48 * z ^ 2 * k * d ^ 20) •
        rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
      (144 * z ^ 2 * b ^ 2 * d ^ 20) •
        rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) +
      (4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2)) • A48 +
      (8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8) • B48 -
      (16 * z ^ 4 * k ^ 2 * d ^ 9) • (Λ * A48 + A48 * Λ) -
      (16 * z ^ 4 * b ^ 2 * k ^ 2 / α) • (A48 * A48);
    (4 * z ^ 2 * k ^ 2 * d ^ 18) * H (2 * z / d) i j = Pclear i j := by
  intro α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H d b k e A48 B48 Pclear
  let h : ℝ := 2 * z / d
  let μ : ℝ := 4 * z ^ 2 * k ^ 2 * d ^ 18
  have hBridge :
      μ * H h i j =
        (9 * d ^ 20) * rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b)) i j +
        μ *
          ((α • (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM +
            (2 : ℝ) • Λ + 1) +
          ((α / 4 - δ) / h ^ 2) • 1 +
          rho ((4 * Complex.I / (q h : ℂ)) •
            ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) -
            (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) •
              (CPhysOutputHermitianSymmetries134.lift L *
                CPhysOutputHermitianSymmetries134.lift L)) +
          (2 - 4 * h ^ 2) • Corr h + (h * p h) • Corrp h -
          (h ^ 2) • (Λ * Corr h + Corr h * Λ) -
          (h ^ 2 * p h / α) • (Corr h * Corr h) :
            Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) i j) :=
    CPhysUnit557Rows02_03Clearing272Bridge.cleared_expansion Cj z hz0 hz1 i j
  have hrho : ∀ (A : Matrix (Fin 24) (Fin 24) ℂ) (i j : Fin (24 + 24)), rho A i j =
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i := fun _ _ _ => rfl
  have hRho :
      rho ((4 * Complex.I / (q h : ℂ)) •
        ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) -
        (((4 * p h / (q h) ^ 2 : ℝ) : ℂ)) •
          (CPhysOutputHermitianSymmetries134.lift L *
            CPhysOutputHermitianSymmetries134.lift L)) =
      (4 / q h) • rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
      (4 * p h / (q h) ^ 2) •
        rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) :=
    rho_term_split rho hrho (q h) (p h)
      ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)
      (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
  have hCorr : Corr h = (d ^ 7)⁻¹ • A48 := corr_eq Cj z
  have hCorrp : Corrp h = (d ^ 7)⁻¹ • B48 := corrp_eq Cj z
  have hAnti : Λ * ((d ^ 7)⁻¹ • A48) + ((d ^ 7)⁻¹ • A48) * Λ = (d ^ 7)⁻¹ • (Λ * A48 + A48 * Λ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  have hSq : ((d ^ 7)⁻¹ • A48) * ((d ^ 7)⁻¹ • A48) = ((d ^ 7)⁻¹ * (d ^ 7)⁻¹) • (A48 * A48) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have s0 : μ * α = 4 * α * z ^ 2 * k ^ 2 * d ^ 18 := by dsimp only [μ]; ring
  have s1 : μ * ((α / 4 - δ) / h ^ 2) = (α / 4 - δ) * k ^ 2 * d ^ 20 := scalar_one z α δ hz0
  have s2 : μ * (4 / q h) = 48 * z ^ 2 * k * d ^ 20 := scalar_mcL z hz0 hz1
  have s3 : μ * (4 * p h / (q h) ^ 2) = 144 * z ^ 2 * b ^ 2 * d ^ 20 := scalar_L2 z hz0 hz1
  have s4 : μ * ((2 - 4 * h ^ 2) * (d ^ 7)⁻¹) = 4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2) := scalar_A48 z
  have s5 : μ * (h * p h * (d ^ 7)⁻¹) = 8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8 := scalar_B48 z hz0 hz1
  have s6 : μ * (h ^ 2 * (d ^ 7)⁻¹) = 16 * z ^ 4 * k ^ 2 * d ^ 9 := scalar_anti z
  have s7 : μ * ((h ^ 2 * p h / α) * ((d ^ 7)⁻¹ * (d ^ 7)⁻¹)) = 16 * z ^ 4 * b ^ 2 * k ^ 2 / α := scalar_sq z α hz0 hz1
  change μ * H h i j = Pclear i j
  rw [hBridge, hRho, hCorr, hCorrp, hAnti, hSq, matrix_clear_combine,
    s0, s1, s2, s3, s4, s5, s6, s7]

end CPhysUnit557PolynomialClearing275
