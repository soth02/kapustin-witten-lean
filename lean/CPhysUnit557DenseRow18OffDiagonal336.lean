import Dense14ModeRows
import CPhysUnit557RawResidualExpansion240
import CPhysUnit557Rows18_19Clearing272Core
import CPhysUnit557Rows12_13Clearing272Core
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557ModeBlockCompression275
import Cert557
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557DenseRow18OffDiagonal336

noncomputable def idxL : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]

noncomputable def raw3L : List (List (List ℚ)) :=
    [
      [
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000), (-27071/250000), (-134731/500000), (25911/1000000), (-25911/1000000)],
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(27071/250000), (25911/1000000), (25911/1000000), (-134731/500000), (27071/250000), (134731/500000), (-25911/1000000), (25911/1000000)],
        [(-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000), (-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)]
      ],
      [
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000), (214281/1000000), (-486087/1000000), (48017/200000), (-48017/200000)],
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-214281/1000000), (48017/200000), (48017/200000), (-486087/1000000), (-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000)],
        [(4213/62500), (-26939/200000), (-26939/200000), (48017/200000), (4213/62500), (-48017/200000), (26939/200000), (-26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)]
      ],
      [
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(33713/1000000), (58747/125000), (58747/125000), (-431311/500000), (33713/1000000), (431311/500000), (-58747/125000), (58747/125000)],
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-33713/1000000), (-58747/125000), (-58747/125000), (431311/500000), (-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000)],
        [(5047/500000), (246317/1000000), (246317/1000000), (-58747/125000), (5047/500000), (58747/125000), (-246317/1000000), (246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)]
      ],
      [
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000), (59857/1000000), (-792249/1000000), (79573/200000), (-79573/200000)],
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-59857/1000000), (79573/200000), (79573/200000), (-792249/1000000), (-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000)],
        [(44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000), (44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)]
      ],
      [
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(-72843/1000000), (138297/500000), (138297/500000), (-112287/200000), (-72843/1000000), (112287/200000), (-138297/500000), (138297/500000)],
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(72843/1000000), (-138297/500000), (-138297/500000), (112287/200000), (72843/1000000), (-112287/200000), (138297/500000), (-138297/500000)],
        [(-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000), (-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)]
      ],
      [
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250), (-2577/100000), (-1419/6250), (97863/1000000), (-97863/1000000)],
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(2577/100000), (97863/1000000), (97863/1000000), (-1419/6250), (2577/100000), (1419/6250), (-97863/1000000), (97863/1000000)],
        [(5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000), (5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)]
      ],
      [
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(-48439/1000000), (932/15625), (932/15625), (-11751/100000), (-48439/1000000), (11751/100000), (-932/15625), (932/15625)],
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(48439/1000000), (-932/15625), (-932/15625), (11751/100000), (48439/1000000), (-11751/100000), (932/15625), (-932/15625)],
        [(-863/125000), (45601/1000000), (45601/1000000), (-932/15625), (-863/125000), (932/15625), (-45601/1000000), (45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)]
      ],
      [
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000), (-30411/1000000), (-18111/250000), (29149/500000), (-29149/500000)],
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(30411/1000000), (29149/500000), (29149/500000), (-18111/250000), (30411/1000000), (18111/250000), (-29149/500000), (29149/500000)],
        [(1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000), (1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)]
      ]
    ]

noncomputable def c3Val (l : Fin 8) (p q : ℕ) : ℝ :=
  ((((raw3L.getD l.val []).getD p []).getD q 0 : ℚ) : ℝ)

noncomputable def a3Val (z : ℝ) (p q : ℕ) : ℝ :=
  let d : ℝ := 1 + z ^ 2
  let e : ℝ := 4 * z - d
  ∑ l : Fin 8, (e ^ l.val * d ^ (7 - l.val)) * c3Val l p q

noncomputable def b3Val (z : ℝ) (p q : ℕ) : ℝ :=
  let d : ℝ := 1 + z ^ 2
  let e : ℝ := 4 * z - d
  ∑ l : Fin 8, (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) * c3Val l p q

noncomputable def Cj_of (raw : Fin 8 → List (List (List ℚ))) :
    Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
  ∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
    ((((((raw b).getD k.val []).getD ((idxL b).idxOf i.val) []).getD
      ((idxL b).idxOf j.val) 0) : ℚ) : ℝ)
  else 0

noncomputable def αL : ℝ := 556 / 557
noncomputable def δL : ℝ := 1 / 557
noncomputable def ΛL : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
noncomputable def GcL : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (KWCPhys363.G i j : ℂ)
noncomputable def rhoL : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
  Fin.addCases
    (fun r : Fin 24 => Fin.addCases
      (fun q : Fin 24 => (A r q).re)
      (fun q : Fin 24 => -(A r q).im) j)
    (fun r : Fin 24 => Fin.addCases
      (fun q : Fin 24 => (A r q).im)
      (fun q : Fin 24 => (A r q).re) j) i

noncomputable def A48_of (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  let d : ℝ := 1 + z ^ 2
  let e : ℝ := 4 * z - d
  ∑ l : Fin 8, (e ^ l.val * d ^ (7 - l.val)) • Cj_of raw l

noncomputable def B48_of (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  let d : ℝ := 1 + z ^ 2
  let e : ℝ := 4 * z - d
  ∑ l : Fin 8, (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) • Cj_of raw l

noncomputable def Pclear_of (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  let d : ℝ := 1 + z ^ 2
  let b : ℝ := 1 - z ^ 2
  let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4
  (9 * d ^ 20) • rhoL (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b)) +
  (4 * αL * z ^ 2 * k ^ 2 * d ^ 18) •
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • ΛL + 1) +
  ((αL / 4 - δL) * k ^ 2 * d ^ 20) • 1 +
  (48 * z ^ 2 * k * d ^ 20) •
    rhoL (Complex.I • ((1 - Complex.I • GcL) * CPhysOutputHermitianSymmetries134.lift KWCPhys363.L)) -
  (144 * z ^ 2 * b ^ 2 * d ^ 20) •
    rhoL (CPhysOutputHermitianSymmetries134.lift KWCPhys363.L * CPhysOutputHermitianSymmetries134.lift KWCPhys363.L) +
  (4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2)) • A48_of z raw +
  (8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8) • B48_of z raw -
  (16 * z ^ 4 * k ^ 2 * d ^ 9) • (ΛL * A48_of z raw + A48_of z raw * ΛL) -
  (16 * z ^ 4 * b ^ 2 * k ^ 2 / αL) • (A48_of z raw * A48_of z raw)

noncomputable def tabL : Fin 8 → B557.Raw3 :=
  ![B557.P_g0, B557.P_g1, B557.P_g2, B557.P_g3,
    B557.P_g4, B557.P_g5, B557.P_g6, B557.P_g7]

noncomputable def denL : Fin 8 → ℝ :=
  ![9677875000000000, 9677875000000000, 9677875000000000,
    9677875000000000, 557, 557, 557, 557]

noncomputable def Q_of (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
    B557.pev (B557.pget (tabL b)
      ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z / denL b
  else 0

theorem idx_disjoint : ∀ b g : Fin 8, b ≠ g → ∀ n ∈ idxL b, n ∉ idxL g := by
  unfold idxL
  decide

theorem Q_collapse (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val ∈ idxL 3) (hj : j.val ∈ idxL 3) :
    Q_of z i j =
      B557.pev (B557.pget (tabL 3) ((idxL 3).idxOf i.val) ((idxL 3).idxOf j.val)) z / denL 3 := by
  unfold Q_of
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · rw [if_pos ⟨hi, hj⟩]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨hib, _⟩
    exact idx_disjoint b 3 hb _ hib hi
  · intro h
    exact absurd (Finset.mem_univ (3 : Fin 8)) h

theorem Cj_of_eq_c3Val (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L)
    (k : Fin 8) (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 3) (hm : m.val ∈ idxL 3) :
    Cj_of raw k i m = c3Val k ((idxL 3).idxOf i.val) ((idxL 3).idxOf m.val) := by
  unfold Cj_of c3Val
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · rw [if_pos ⟨hi, hm⟩, hraw3]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨hib, _⟩
    exact idx_disjoint b 3 hb _ hib hi
  · intro h
    exact absurd (Finset.mem_univ (3 : Fin 8)) h

theorem Cj_of_eq_zero (raw : Fin 8 → List (List (List ℚ)))
    (k : Fin 8) (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 3) (hm : m.val ∉ idxL 3) :
    Cj_of raw k i m = 0 := by
  unfold Cj_of
  rw [Finset.sum_eq_single (3 : Fin 8)]
  · rw [if_neg (fun h => hm h.2)]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨hib, _⟩
    exact idx_disjoint b 3 hb _ hib hi
  · intro h
    exact absurd (Finset.mem_univ (3 : Fin 8)) h

theorem A48_of_eq_a3Val (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L)
    (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 3) (hm : m.val ∈ idxL 3) :
    A48_of z raw i m = a3Val z ((idxL 3).idxOf i.val) ((idxL 3).idxOf m.val) := by
  simp only [A48_of, a3Val, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Cj_of_eq_c3Val raw hraw3 l i m hi hm]

theorem A48_of_eq_zero (z : ℝ) (raw : Fin 8 → List (List (List ℚ)))
    (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 3) (hm : m.val ∉ idxL 3) :
    A48_of z raw i m = 0 := by
  simp only [A48_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [Cj_of_eq_zero raw l i m hi hm, mul_zero]

theorem B48_of_eq_b3Val (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L)
    (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 3) (hm : m.val ∈ idxL 3) :
    B48_of z raw i m = b3Val z ((idxL 3).idxOf i.val) ((idxL 3).idxOf m.val) := by
  simp only [B48_of, b3Val, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Cj_of_eq_c3Val raw hraw3 l i m hi hm]

theorem mem_idxL3_iff (m : Fin (24 + 24)) :
    m.val ∈ idxL 3 ↔
      m = Fin.castAdd 24 3 ∨ m = Fin.castAdd 24 13 ∨ m = Fin.castAdd 24 17 ∨
      m = Fin.castAdd 24 18 ∨ m = Fin.natAdd 24 0 ∨ m = Fin.natAdd 24 9 ∨
      m = Fin.natAdd 24 14 ∨ m = Fin.natAdd 24 16 := by
  revert m
  unfold idxL
  decide

theorem sum_idxL3 (f : Fin (24 + 24) → ℝ)
    (hf : ∀ m : Fin (24 + 24), m.val ∉ idxL 3 → f m = 0) :
    (∑ m : Fin (24 + 24), f m) =
      f (Fin.castAdd 24 3) + f (Fin.castAdd 24 13) + f (Fin.castAdd 24 17) +
      f (Fin.castAdd 24 18) + f (Fin.natAdd 24 0) + f (Fin.natAdd 24 9) +
      f (Fin.natAdd 24 14) + f (Fin.natAdd 24 16) := by
  have hsub : (∑ m : Fin (24 + 24), f m) =
      ∑ m ∈ ({Fin.castAdd 24 3, Fin.castAdd 24 13, Fin.castAdd 24 17,
              Fin.castAdd 24 18, Fin.natAdd 24 0, Fin.natAdd 24 9,
              Fin.natAdd 24 14, Fin.natAdd 24 16} : Finset (Fin (24 + 24))), f m := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun m _ hm => hf m ?_)
    intro hm3
    apply hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (mem_idxL3_iff m).mp hm3
  rw [hsub]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

theorem row18_mem_idxL3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 := by
  unfold idxL; decide

theorem row18_idxOf_idxL3 : (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := by
  unfold idxL; decide

theorem A48_of_mul_row18 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L)
    (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (j : Fin (24 + 24)) :
    (A48_of z raw * M) (Fin.castAdd 24 18) j =
      a3Val z 3 0 * M (Fin.castAdd 24 3) j +
      a3Val z 3 1 * M (Fin.castAdd 24 13) j +
      a3Val z 3 2 * M (Fin.castAdd 24 17) j +
      a3Val z 3 3 * M (Fin.castAdd 24 18) j +
      a3Val z 3 4 * M (Fin.natAdd 24 0) j +
      a3Val z 3 5 * M (Fin.natAdd 24 9) j +
      a3Val z 3 6 * M (Fin.natAdd 24 14) j +
      a3Val z 3 7 * M (Fin.natAdd 24 16) j := by
  rw [Matrix.mul_apply, sum_idxL3]
  · have h0 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
    have h1 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
    have h2 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
    have h3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := ⟨row18_mem_idxL3, row18_idxOf_idxL3⟩
    have h4 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
    have h5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
    have h6 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
    have h7 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
    rw [A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 h0.1,
        A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 h1.1,
        A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 h2.1,
        A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 h3.1,
        A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 h4.1,
        A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 h5.1,
        A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 h6.1,
        A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 h7.1,
        row18_idxOf_idxL3, h0.2, h1.2, h2.2, h4.2, h5.2, h6.2, h7.2]
  · intro m hm
    rw [A48_of_eq_zero z raw (Fin.castAdd 24 18) m row18_mem_idxL3 hm, zero_mul]

theorem Lambda_row_3 (j : Fin (24 + 24)) :
    ΛL (Fin.castAdd 24 3) j = if j = 3 then (1 : ℝ) else 0 :=
  CPhysUnit557DenseRows14Polynomial279.lam_3 j

theorem Lambda_row_13 (j : Fin (24 + 24)) :
    ΛL (Fin.castAdd 24 13) j = (if j = 13 then (1 : ℝ) else 0) + (if j = 38 then (-1 : ℝ) else 0) :=
  CPhysUnit557DenseRows14Polynomial279.lam_13 j

theorem Lambda_row_17 (j : Fin (24 + 24)) :
    ΛL (Fin.castAdd 24 17) j = (if j = 17 then (1 : ℝ) else 0) + (if j = 40 then (1 : ℝ) else 0) :=
  CPhysUnit557DenseRows14Polynomial279.lam_17 j

theorem Lambda_row_18 (j : Fin (24 + 24)) :
    ΛL (Fin.castAdd 24 18) j =
      (if j = Fin.castAdd 24 18 then (1 : ℝ) else 0) +
      (if j = Fin.natAdd 24 9 then (1 : ℝ) else 0) :=
  CPhysUnit557DenseRows14Polynomial279.lam_18 j

theorem Lambda_row_24 (j : Fin (24 + 24)) :
    ΛL (Fin.natAdd 24 0) j = if j = 24 then (1 : ℝ) else 0 :=
  CPhysUnit557DenseRows14Polynomial279.lam_24 j

theorem Lambda_row_33 (j : Fin (24 + 24)) :
    ΛL (Fin.natAdd 24 9) j = (if j = 33 then (1 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) :=
  CPhysUnit557DenseRows14Polynomial279.lam_33 j

theorem Lambda_row_38 (j : Fin (24 + 24)) :
    ΛL (Fin.natAdd 24 14) j = (if j = 38 then (1 : ℝ) else 0) + (if j = 13 then (-1 : ℝ) else 0) :=
  CPhysUnit557DenseRows14Polynomial279.lam_38 j

theorem Lambda_row_40 (j : Fin (24 + 24)) :
    ΛL (Fin.natAdd 24 16) j = (if j = 40 then (1 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) :=
  CPhysUnit557DenseRows14Polynomial279.lam_40 j

theorem Lambda_mul_row18 (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (j : Fin (24 + 24)) :
    (ΛL * M) (Fin.castAdd 24 18) j = M (Fin.castAdd 24 18) j + M (Fin.natAdd 24 9) j := by
  simp only [Matrix.mul_apply, Lambda_row_18, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem rhoL_rr (A : Matrix (Fin 24) (Fin 24) ℂ) (r c : Fin 24) :
    rhoL A (Fin.castAdd 24 r) (Fin.castAdd 24 c) = (A r c).re := by
  simp only [rhoL, Fin.addCases_left]

theorem rhoL_ri (A : Matrix (Fin 24) (Fin 24) ℂ) (r c : Fin 24) :
    rhoL A (Fin.castAdd 24 r) (Fin.natAdd 24 c) = -(A r c).im := by
  simp only [rhoL, Fin.addCases_left, Fin.addCases_right]

theorem lift_re (A : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift A r c).re = A r c := by
  simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re]

theorem lift_im (A : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift A r c).im = 0 := by
  simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im]

theorem ofReal_ite_one (x a : Fin 24) :
    (((if x = a then (1 : ℝ) else 0) : ℝ) : ℂ) = if x = a then (1 : ℂ) else 0 := by
  split_ifs <;> simp

theorem rhoL_litN_rr (z b : ℝ) (c : Fin 24) :
    rhoL (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b))
      (Fin.castAdd 24 18) (Fin.castAdd 24 c) =
      (b ^ 4) * ((if c = 13 then 2 else 0) + (if c = 17 then 2 else 0) + (if c = 18 then 2 else 0)) +
      (b ^ 2 * (2 * z) ^ 2) * ((if c = 13 then 8 else 0) + (if c = 17 then 8 else 0)) +
      (b * (2 * z) ^ 3) * 0 + ((2 * z) ^ 4) * 0 := by
  rw [rhoL_rr, lift_re, CPhysUnit557Rows18_19Clearing272.N_row_18]

theorem rhoL_litN_ri (z b : ℝ) (c : Fin 24) :
    rhoL (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b))
      (Fin.castAdd 24 18) (Fin.natAdd 24 c) = 0 := by
  rw [rhoL_ri, lift_im, neg_zero]

theorem term4_entry18 (c : Fin 24) :
    (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcL) *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L) 18 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [GcL, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    CPhysUnit557Rows18_19Clearing272.G_row_18, sub_mul,
    ofReal_ite_one, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    CPhysUnit557Rows18_19Clearing272.L_row_18, CPhysUnit557Rows18_19Clearing272.L_row_9]
  norm_num

theorem rhoL_term4_rr (c : Fin 24) :
    rhoL (Complex.I • (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcL) *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L))
      (Fin.castAdd 24 18) (Fin.castAdd 24 c) = 0 := by
  rw [rhoL_rr, Matrix.smul_apply, smul_eq_mul, term4_entry18, mul_zero, Complex.zero_re]

theorem rhoL_term4_ri (c : Fin 24) :
    rhoL (Complex.I • (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcL) *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L))
      (Fin.castAdd 24 18) (Fin.natAdd 24 c) = 0 := by
  rw [rhoL_ri, Matrix.smul_apply, smul_eq_mul, term4_entry18, mul_zero, Complex.zero_im, neg_zero]

theorem term5_entry18 (c : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift KWCPhys363.L *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L) 18 c = 0 := by
  rw [Matrix.mul_apply]
  simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    CPhysUnit557Rows18_19Clearing272.L_row_18, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]

theorem rhoL_term5_rr (c : Fin 24) :
    rhoL (CPhysOutputHermitianSymmetries134.lift KWCPhys363.L *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L)
      (Fin.castAdd 24 18) (Fin.castAdd 24 c) = 0 := by
  rw [rhoL_rr, term5_entry18, Complex.zero_re]

theorem rhoL_term5_ri (c : Fin 24) :
    rhoL (CPhysOutputHermitianSymmetries134.lift KWCPhys363.L *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L)
      (Fin.castAdd 24 18) (Fin.natAdd 24 c) = 0 := by
  rw [rhoL_ri, term5_entry18, Complex.zero_im, neg_zero]

theorem A48_Lambda_row18_3 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    (A48_of z raw * ΛL) (Fin.castAdd 24 18) (Fin.castAdd 24 3) = a3Val z 3 0 := by
  rw [A48_of_mul_row18 z raw hraw3 ΛL (Fin.castAdd 24 3),
      Lambda_row_3, Lambda_row_13, Lambda_row_17, Lambda_row_18,
      Lambda_row_24, Lambda_row_33, Lambda_row_38, Lambda_row_40]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem A48_Lambda_row18_13 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    (A48_of z raw * ΛL) (Fin.castAdd 24 18) (Fin.castAdd 24 13) = a3Val z 3 1 - a3Val z 3 6 := by
  rw [A48_of_mul_row18 z raw hraw3 ΛL (Fin.castAdd 24 13),
      Lambda_row_3, Lambda_row_13, Lambda_row_17, Lambda_row_18,
      Lambda_row_24, Lambda_row_33, Lambda_row_38, Lambda_row_40]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

theorem A48_Lambda_row18_17 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    (A48_of z raw * ΛL) (Fin.castAdd 24 18) (Fin.castAdd 24 17) = a3Val z 3 2 + a3Val z 3 7 := by
  rw [A48_of_mul_row18 z raw hraw3 ΛL (Fin.castAdd 24 17),
      Lambda_row_3, Lambda_row_13, Lambda_row_17, Lambda_row_18,
      Lambda_row_24, Lambda_row_33, Lambda_row_38, Lambda_row_40]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem A48_Lambda_row18_24 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    (A48_of z raw * ΛL) (Fin.castAdd 24 18) (Fin.natAdd 24 0) = a3Val z 3 4 := by
  rw [A48_of_mul_row18 z raw hraw3 ΛL (Fin.natAdd 24 0),
      Lambda_row_3, Lambda_row_13, Lambda_row_17, Lambda_row_18,
      Lambda_row_24, Lambda_row_33, Lambda_row_38, Lambda_row_40]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem A48_Lambda_row18_33 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    (A48_of z raw * ΛL) (Fin.castAdd 24 18) (Fin.natAdd 24 9) = a3Val z 3 3 + a3Val z 3 5 := by
  rw [A48_of_mul_row18 z raw hraw3 ΛL (Fin.natAdd 24 9),
      Lambda_row_3, Lambda_row_13, Lambda_row_17, Lambda_row_18,
      Lambda_row_24, Lambda_row_33, Lambda_row_38, Lambda_row_40]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem A48_Lambda_row18_38 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    (A48_of z raw * ΛL) (Fin.castAdd 24 18) (Fin.natAdd 24 14) = -a3Val z 3 1 + a3Val z 3 6 := by
  rw [A48_of_mul_row18 z raw hraw3 ΛL (Fin.natAdd 24 14),
      Lambda_row_3, Lambda_row_13, Lambda_row_17, Lambda_row_18,
      Lambda_row_24, Lambda_row_33, Lambda_row_38, Lambda_row_40]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem A48_Lambda_row18_40 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    (A48_of z raw * ΛL) (Fin.castAdd 24 18) (Fin.natAdd 24 16) = a3Val z 3 2 + a3Val z 3 7 := by
  rw [A48_of_mul_row18 z raw hraw3 ΛL (Fin.natAdd 24 16),
      Lambda_row_3, Lambda_row_13, Lambda_row_17, Lambda_row_18,
      Lambda_row_24, Lambda_row_33, Lambda_row_38, Lambda_row_40]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem a3Val_rep_0 (z : ℝ) : a3Val z 0 0 = (-72491 / 1000000 : ℝ) + (45633 / 250000 : ℝ) * z + (-336493 / 1000000 : ℝ) * z ^ 2 + (-315509 / 125000 : ℝ) * z ^ 3 + (23577401 / 1000000 : ℝ) * z ^ 4 + (-20996849 / 250000 : ℝ) * z ^ 5 + (188544927 / 1000000 : ℝ) * z ^ 6 + (-3048647 / 12500 : ℝ) * z ^ 7 + (188544927 / 1000000 : ℝ) * z ^ 8 + (-20996849 / 250000 : ℝ) * z ^ 9 + (23577401 / 1000000 : ℝ) * z ^ 10 + (-315509 / 125000 : ℝ) * z ^ 11 + (-336493 / 1000000 : ℝ) * z ^ 12 + (45633 / 250000 : ℝ) * z ^ 13 + (-72491 / 1000000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 0 []).getD 0 0 : ℚ) = (-25061 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 0 []).getD 0 0 : ℚ) = (59509 / 1000000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 0 []).getD 0 0 : ℚ) = (26619 / 1000000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 0 []).getD 0 0 : ℚ) = (12507 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 0 []).getD 0 0 : ℚ) = (-1167 / 250000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 0 []).getD 0 0 : ℚ) = (-3943 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 0 []).getD 0 0 : ℚ) = (-98 / 15625 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 0 []).getD 0 0 : ℚ) = (-1241 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_1 (z : ℝ) : a3Val z 0 1 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 0 []).getD 1 0 : ℚ) = (22527 / 200000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 0 []).getD 1 0 : ℚ) = (-4213 / 62500 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 0 []).getD 1 0 : ℚ) = (-5047 / 500000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 0 []).getD 1 0 : ℚ) = (-44533 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 0 []).getD 1 0 : ℚ) = (16459 / 1000000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 0 []).getD 1 0 : ℚ) = (-5393 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 0 []).getD 1 0 : ℚ) = (863 / 125000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 0 []).getD 1 0 : ℚ) = (-1451 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_2 (z : ℝ) : a3Val z 0 3 = (-41381 / 100000 : ℝ) + (113341 / 50000 : ℝ) * z + (-950739 / 100000 : ℝ) * z ^ 2 + (1683507 / 125000 : ℝ) * z ^ 3 + (29535491 / 500000 : ℝ) * z ^ 4 + (-87316641 / 250000 : ℝ) * z ^ 5 + (447695637 / 500000 : ℝ) * z ^ 6 + (-76199339 / 62500 : ℝ) * z ^ 7 + (447695637 / 500000 : ℝ) * z ^ 8 + (-87316641 / 250000 : ℝ) * z ^ 9 + (29535491 / 500000 : ℝ) * z ^ 10 + (1683507 / 125000 : ℝ) * z ^ 11 + (-950739 / 100000 : ℝ) * z ^ 12 + (113341 / 50000 : ℝ) * z ^ 13 + (-41381 / 100000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 0 []).getD 3 0 : ℚ) = (-27071 / 250000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 0 []).getD 3 0 : ℚ) = (214281 / 1000000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 0 []).getD 3 0 : ℚ) = (33713 / 1000000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 0 []).getD 3 0 : ℚ) = (59857 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 0 []).getD 3 0 : ℚ) = (-72843 / 1000000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 0 []).getD 3 0 : ℚ) = (-2577 / 100000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 0 []).getD 3 0 : ℚ) = (-48439 / 1000000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 0 []).getD 3 0 : ℚ) = (-30411 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_3 (z : ℝ) : a3Val z 0 5 = (41381 / 100000 : ℝ) + (-113341 / 50000 : ℝ) * z + (950739 / 100000 : ℝ) * z ^ 2 + (-1683507 / 125000 : ℝ) * z ^ 3 + (-29535491 / 500000 : ℝ) * z ^ 4 + (87316641 / 250000 : ℝ) * z ^ 5 + (-447695637 / 500000 : ℝ) * z ^ 6 + (76199339 / 62500 : ℝ) * z ^ 7 + (-447695637 / 500000 : ℝ) * z ^ 8 + (87316641 / 250000 : ℝ) * z ^ 9 + (-29535491 / 500000 : ℝ) * z ^ 10 + (-1683507 / 125000 : ℝ) * z ^ 11 + (950739 / 100000 : ℝ) * z ^ 12 + (-113341 / 50000 : ℝ) * z ^ 13 + (41381 / 100000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 0 []).getD 5 0 : ℚ) = (27071 / 250000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 0 []).getD 5 0 : ℚ) = (-214281 / 1000000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 0 []).getD 5 0 : ℚ) = (-33713 / 1000000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 0 []).getD 5 0 : ℚ) = (-59857 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 0 []).getD 5 0 : ℚ) = (72843 / 1000000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 0 []).getD 5 0 : ℚ) = (2577 / 100000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 0 []).getD 5 0 : ℚ) = (48439 / 1000000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 0 []).getD 5 0 : ℚ) = (30411 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_4 (z : ℝ) : a3Val z 0 6 = (-244689 / 1000000 : ℝ) + (325201 / 250000 : ℝ) * z + (-8276343 / 1000000 : ℝ) * z ^ 2 + (760183 / 25000 : ℝ) * z ^ 3 + (-88584933 / 1000000 : ℝ) * z ^ 4 + (47266239 / 250000 : ℝ) * z ^ 5 + (-295967763 / 1000000 : ℝ) * z ^ 6 + (21480629 / 62500 : ℝ) * z ^ 7 + (-295967763 / 1000000 : ℝ) * z ^ 8 + (47266239 / 250000 : ℝ) * z ^ 9 + (-88584933 / 1000000 : ℝ) * z ^ 10 + (760183 / 25000 : ℝ) * z ^ 11 + (-8276343 / 1000000 : ℝ) * z ^ 12 + (325201 / 250000 : ℝ) * z ^ 13 + (-244689 / 1000000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 0 []).getD 6 0 : ℚ) = (-22527 / 200000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 0 []).getD 6 0 : ℚ) = (4213 / 62500 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 0 []).getD 6 0 : ℚ) = (5047 / 500000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 0 []).getD 6 0 : ℚ) = (44533 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 0 []).getD 6 0 : ℚ) = (-16459 / 1000000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 0 []).getD 6 0 : ℚ) = (5393 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 0 []).getD 6 0 : ℚ) = (-863 / 125000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 0 []).getD 6 0 : ℚ) = (1451 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_5 (z : ℝ) : a3Val z 1 1 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 1 []).getD 1 0 : ℚ) = (-9411 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 1 []).getD 1 0 : ℚ) = (26939 / 200000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 1 []).getD 1 0 : ℚ) = (-246317 / 1000000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 1 []).getD 1 0 : ℚ) = (205049 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 1 []).getD 1 0 : ℚ) = (-130493 / 1000000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 1 []).getD 1 0 : ℚ) = (5019 / 125000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 1 []).getD 1 0 : ℚ) = (-45601 / 1000000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 1 []).getD 1 0 : ℚ) = (5313 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_6 (z : ℝ) : a3Val z 1 3 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 1 []).getD 3 0 : ℚ) = (-25911 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 1 []).getD 3 0 : ℚ) = (-48017 / 200000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 1 []).getD 3 0 : ℚ) = (58747 / 125000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 1 []).getD 3 0 : ℚ) = (-79573 / 200000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 1 []).getD 3 0 : ℚ) = (138297 / 500000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 1 []).getD 3 0 : ℚ) = (-97863 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 1 []).getD 3 0 : ℚ) = (932 / 15625 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 1 []).getD 3 0 : ℚ) = (-29149 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_7 (z : ℝ) : a3Val z 1 5 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 1 []).getD 5 0 : ℚ) = (25911 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 1 []).getD 5 0 : ℚ) = (48017 / 200000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 1 []).getD 5 0 : ℚ) = (-58747 / 125000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 1 []).getD 5 0 : ℚ) = (79573 / 200000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 1 []).getD 5 0 : ℚ) = (-138297 / 500000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 1 []).getD 5 0 : ℚ) = (97863 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 1 []).getD 5 0 : ℚ) = (-932 / 15625 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 1 []).getD 5 0 : ℚ) = (29149 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_8 (z : ℝ) : a3Val z 1 6 = (817031 / 1000000 : ℝ) + (-455201 / 50000 : ℝ) * z + (51183697 / 1000000 : ℝ) * z ^ 2 + (-24640143 / 125000 : ℝ) * z ^ 3 + (551993139 / 1000000 : ℝ) * z ^ 4 + (-57104367 / 50000 : ℝ) * z ^ 5 + (1744896181 / 1000000 : ℝ) * z ^ 6 + (-124699289 / 62500 : ℝ) * z ^ 7 + (1744896181 / 1000000 : ℝ) * z ^ 8 + (-57104367 / 50000 : ℝ) * z ^ 9 + (551993139 / 1000000 : ℝ) * z ^ 10 + (-24640143 / 125000 : ℝ) * z ^ 11 + (51183697 / 1000000 : ℝ) * z ^ 12 + (-455201 / 50000 : ℝ) * z ^ 13 + (817031 / 1000000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 1 []).getD 6 0 : ℚ) = (9411 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 1 []).getD 6 0 : ℚ) = (-26939 / 200000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 1 []).getD 6 0 : ℚ) = (246317 / 1000000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 1 []).getD 6 0 : ℚ) = (-205049 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 1 []).getD 6 0 : ℚ) = (130493 / 1000000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 1 []).getD 6 0 : ℚ) = (-5019 / 125000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 1 []).getD 6 0 : ℚ) = (45601 / 1000000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 1 []).getD 6 0 : ℚ) = (-5313 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_9 (z : ℝ) : a3Val z 3 3 = (-113997 / 40000 : ℝ) + (4590593 / 125000 : ℝ) * z + (-214547123 / 1000000 : ℝ) * z ^ 2 + (10909659 / 12500 : ℝ) * z ^ 3 + (-513502373 / 200000 : ℝ) * z ^ 4 + (141821859 / 25000 : ℝ) * z ^ 5 + (-9208184783 / 1000000 : ℝ) * z ^ 6 + (339392977 / 31250 : ℝ) * z ^ 7 + (-9208184783 / 1000000 : ℝ) * z ^ 8 + (141821859 / 25000 : ℝ) * z ^ 9 + (-513502373 / 200000 : ℝ) * z ^ 10 + (10909659 / 12500 : ℝ) * z ^ 11 + (-214547123 / 1000000 : ℝ) * z ^ 12 + (4590593 / 125000 : ℝ) * z ^ 13 + (-113997 / 40000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 3 0 : ℚ) = (134731 / 500000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 3 0 : ℚ) = (486087 / 1000000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 3 0 : ℚ) = (-431311 / 500000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 3 0 : ℚ) = (792249 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 3 0 : ℚ) = (-112287 / 200000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 3 0 : ℚ) = (1419 / 6250 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 3 0 : ℚ) = (-11751 / 100000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 3 0 : ℚ) = (18111 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_rep_10 (z : ℝ) : a3Val z 3 5 = (113997 / 40000 : ℝ) + (-4590593 / 125000 : ℝ) * z + (214547123 / 1000000 : ℝ) * z ^ 2 + (-10909659 / 12500 : ℝ) * z ^ 3 + (513502373 / 200000 : ℝ) * z ^ 4 + (-141821859 / 25000 : ℝ) * z ^ 5 + (9208184783 / 1000000 : ℝ) * z ^ 6 + (-339392977 / 31250 : ℝ) * z ^ 7 + (9208184783 / 1000000 : ℝ) * z ^ 8 + (-141821859 / 25000 : ℝ) * z ^ 9 + (513502373 / 200000 : ℝ) * z ^ 10 + (-10909659 / 12500 : ℝ) * z ^ 11 + (214547123 / 1000000 : ℝ) * z ^ 12 + (-4590593 / 125000 : ℝ) * z ^ 13 + (113997 / 40000 : ℝ) * z ^ 14 := by
  unfold a3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 5 0 : ℚ) = (-134731 / 500000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 5 0 : ℚ) = (-486087 / 1000000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 5 0 : ℚ) = (431311 / 500000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 5 0 : ℚ) = (-792249 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 5 0 : ℚ) = (112287 / 200000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 5 0 : ℚ) = (-1419 / 6250 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 5 0 : ℚ) = (11751 / 100000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 5 0 : ℚ) = (-18111 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a3Val_0_0 (z : ℝ) : a3Val z 0 0 = (-72491 / 1000000 : ℝ) + (45633 / 250000 : ℝ) * z + (-336493 / 1000000 : ℝ) * z ^ 2 + (-315509 / 125000 : ℝ) * z ^ 3 + (23577401 / 1000000 : ℝ) * z ^ 4 + (-20996849 / 250000 : ℝ) * z ^ 5 + (188544927 / 1000000 : ℝ) * z ^ 6 + (-3048647 / 12500 : ℝ) * z ^ 7 + (188544927 / 1000000 : ℝ) * z ^ 8 + (-20996849 / 250000 : ℝ) * z ^ 9 + (23577401 / 1000000 : ℝ) * z ^ 10 + (-315509 / 125000 : ℝ) * z ^ 11 + (-336493 / 1000000 : ℝ) * z ^ 12 + (45633 / 250000 : ℝ) * z ^ 13 + (-72491 / 1000000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_0 z

theorem a3Val_0_1 (z : ℝ) : a3Val z 0 1 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_1 z

theorem a3Val_0_2 (z : ℝ) : a3Val z 0 2 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 0 2 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_0_3 (z : ℝ) : a3Val z 0 3 = (-41381 / 100000 : ℝ) + (113341 / 50000 : ℝ) * z + (-950739 / 100000 : ℝ) * z ^ 2 + (1683507 / 125000 : ℝ) * z ^ 3 + (29535491 / 500000 : ℝ) * z ^ 4 + (-87316641 / 250000 : ℝ) * z ^ 5 + (447695637 / 500000 : ℝ) * z ^ 6 + (-76199339 / 62500 : ℝ) * z ^ 7 + (447695637 / 500000 : ℝ) * z ^ 8 + (-87316641 / 250000 : ℝ) * z ^ 9 + (29535491 / 500000 : ℝ) * z ^ 10 + (1683507 / 125000 : ℝ) * z ^ 11 + (-950739 / 100000 : ℝ) * z ^ 12 + (113341 / 50000 : ℝ) * z ^ 13 + (-41381 / 100000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_2 z

theorem a3Val_0_4 (z : ℝ) : a3Val z 0 4 = (-72491 / 1000000 : ℝ) + (45633 / 250000 : ℝ) * z + (-336493 / 1000000 : ℝ) * z ^ 2 + (-315509 / 125000 : ℝ) * z ^ 3 + (23577401 / 1000000 : ℝ) * z ^ 4 + (-20996849 / 250000 : ℝ) * z ^ 5 + (188544927 / 1000000 : ℝ) * z ^ 6 + (-3048647 / 12500 : ℝ) * z ^ 7 + (188544927 / 1000000 : ℝ) * z ^ 8 + (-20996849 / 250000 : ℝ) * z ^ 9 + (23577401 / 1000000 : ℝ) * z ^ 10 + (-315509 / 125000 : ℝ) * z ^ 11 + (-336493 / 1000000 : ℝ) * z ^ 12 + (45633 / 250000 : ℝ) * z ^ 13 + (-72491 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 0 4 = a3Val z 0 0 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_0 z]

theorem a3Val_0_5 (z : ℝ) : a3Val z 0 5 = (41381 / 100000 : ℝ) + (-113341 / 50000 : ℝ) * z + (950739 / 100000 : ℝ) * z ^ 2 + (-1683507 / 125000 : ℝ) * z ^ 3 + (-29535491 / 500000 : ℝ) * z ^ 4 + (87316641 / 250000 : ℝ) * z ^ 5 + (-447695637 / 500000 : ℝ) * z ^ 6 + (76199339 / 62500 : ℝ) * z ^ 7 + (-447695637 / 500000 : ℝ) * z ^ 8 + (87316641 / 250000 : ℝ) * z ^ 9 + (-29535491 / 500000 : ℝ) * z ^ 10 + (-1683507 / 125000 : ℝ) * z ^ 11 + (950739 / 100000 : ℝ) * z ^ 12 + (-113341 / 50000 : ℝ) * z ^ 13 + (41381 / 100000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_3 z

theorem a3Val_0_6 (z : ℝ) : a3Val z 0 6 = (-244689 / 1000000 : ℝ) + (325201 / 250000 : ℝ) * z + (-8276343 / 1000000 : ℝ) * z ^ 2 + (760183 / 25000 : ℝ) * z ^ 3 + (-88584933 / 1000000 : ℝ) * z ^ 4 + (47266239 / 250000 : ℝ) * z ^ 5 + (-295967763 / 1000000 : ℝ) * z ^ 6 + (21480629 / 62500 : ℝ) * z ^ 7 + (-295967763 / 1000000 : ℝ) * z ^ 8 + (47266239 / 250000 : ℝ) * z ^ 9 + (-88584933 / 1000000 : ℝ) * z ^ 10 + (760183 / 25000 : ℝ) * z ^ 11 + (-8276343 / 1000000 : ℝ) * z ^ 12 + (325201 / 250000 : ℝ) * z ^ 13 + (-244689 / 1000000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_4 z

theorem a3Val_0_7 (z : ℝ) : a3Val z 0 7 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 0 7 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_1_0 (z : ℝ) : a3Val z 1 0 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 1 0 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_1_1 (z : ℝ) : a3Val z 1 1 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_5 z

theorem a3Val_1_2 (z : ℝ) : a3Val z 1 2 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 1 2 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem a3Val_1_3 (z : ℝ) : a3Val z 1 3 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_6 z

theorem a3Val_1_4 (z : ℝ) : a3Val z 1 4 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 1 4 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_1_5 (z : ℝ) : a3Val z 1 5 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_7 z

theorem a3Val_1_6 (z : ℝ) : a3Val z 1 6 = (817031 / 1000000 : ℝ) + (-455201 / 50000 : ℝ) * z + (51183697 / 1000000 : ℝ) * z ^ 2 + (-24640143 / 125000 : ℝ) * z ^ 3 + (551993139 / 1000000 : ℝ) * z ^ 4 + (-57104367 / 50000 : ℝ) * z ^ 5 + (1744896181 / 1000000 : ℝ) * z ^ 6 + (-124699289 / 62500 : ℝ) * z ^ 7 + (1744896181 / 1000000 : ℝ) * z ^ 8 + (-57104367 / 50000 : ℝ) * z ^ 9 + (551993139 / 1000000 : ℝ) * z ^ 10 + (-24640143 / 125000 : ℝ) * z ^ 11 + (51183697 / 1000000 : ℝ) * z ^ 12 + (-455201 / 50000 : ℝ) * z ^ 13 + (817031 / 1000000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_8 z

theorem a3Val_1_7 (z : ℝ) : a3Val z 1 7 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 1 7 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem a3Val_2_0 (z : ℝ) : a3Val z 2 0 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 2 0 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_2_1 (z : ℝ) : a3Val z 2 1 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 2 1 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem a3Val_2_2 (z : ℝ) : a3Val z 2 2 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 2 2 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem a3Val_2_3 (z : ℝ) : a3Val z 2 3 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 2 3 = a3Val z 1 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_6 z]

theorem a3Val_2_4 (z : ℝ) : a3Val z 2 4 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 2 4 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_2_5 (z : ℝ) : a3Val z 2 5 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 2 5 = a3Val z 1 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_7 z]

theorem a3Val_2_6 (z : ℝ) : a3Val z 2 6 = (817031 / 1000000 : ℝ) + (-455201 / 50000 : ℝ) * z + (51183697 / 1000000 : ℝ) * z ^ 2 + (-24640143 / 125000 : ℝ) * z ^ 3 + (551993139 / 1000000 : ℝ) * z ^ 4 + (-57104367 / 50000 : ℝ) * z ^ 5 + (1744896181 / 1000000 : ℝ) * z ^ 6 + (-124699289 / 62500 : ℝ) * z ^ 7 + (1744896181 / 1000000 : ℝ) * z ^ 8 + (-57104367 / 50000 : ℝ) * z ^ 9 + (551993139 / 1000000 : ℝ) * z ^ 10 + (-24640143 / 125000 : ℝ) * z ^ 11 + (51183697 / 1000000 : ℝ) * z ^ 12 + (-455201 / 50000 : ℝ) * z ^ 13 + (817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 2 6 = a3Val z 1 6 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_8 z]

theorem a3Val_2_7 (z : ℝ) : a3Val z 2 7 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 2 7 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem a3Val_3_0 (z : ℝ) : a3Val z 3 0 = (-41381 / 100000 : ℝ) + (113341 / 50000 : ℝ) * z + (-950739 / 100000 : ℝ) * z ^ 2 + (1683507 / 125000 : ℝ) * z ^ 3 + (29535491 / 500000 : ℝ) * z ^ 4 + (-87316641 / 250000 : ℝ) * z ^ 5 + (447695637 / 500000 : ℝ) * z ^ 6 + (-76199339 / 62500 : ℝ) * z ^ 7 + (447695637 / 500000 : ℝ) * z ^ 8 + (-87316641 / 250000 : ℝ) * z ^ 9 + (29535491 / 500000 : ℝ) * z ^ 10 + (1683507 / 125000 : ℝ) * z ^ 11 + (-950739 / 100000 : ℝ) * z ^ 12 + (113341 / 50000 : ℝ) * z ^ 13 + (-41381 / 100000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 3 0 = a3Val z 0 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_2 z]

theorem a3Val_3_1 (z : ℝ) : a3Val z 3 1 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 3 1 = a3Val z 1 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_6 z]

theorem a3Val_3_2 (z : ℝ) : a3Val z 3 2 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 3 2 = a3Val z 1 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_6 z]

theorem a3Val_3_3 (z : ℝ) : a3Val z 3 3 = (-113997 / 40000 : ℝ) + (4590593 / 125000 : ℝ) * z + (-214547123 / 1000000 : ℝ) * z ^ 2 + (10909659 / 12500 : ℝ) * z ^ 3 + (-513502373 / 200000 : ℝ) * z ^ 4 + (141821859 / 25000 : ℝ) * z ^ 5 + (-9208184783 / 1000000 : ℝ) * z ^ 6 + (339392977 / 31250 : ℝ) * z ^ 7 + (-9208184783 / 1000000 : ℝ) * z ^ 8 + (141821859 / 25000 : ℝ) * z ^ 9 + (-513502373 / 200000 : ℝ) * z ^ 10 + (10909659 / 12500 : ℝ) * z ^ 11 + (-214547123 / 1000000 : ℝ) * z ^ 12 + (4590593 / 125000 : ℝ) * z ^ 13 + (-113997 / 40000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_9 z

theorem a3Val_3_4 (z : ℝ) : a3Val z 3 4 = (-41381 / 100000 : ℝ) + (113341 / 50000 : ℝ) * z + (-950739 / 100000 : ℝ) * z ^ 2 + (1683507 / 125000 : ℝ) * z ^ 3 + (29535491 / 500000 : ℝ) * z ^ 4 + (-87316641 / 250000 : ℝ) * z ^ 5 + (447695637 / 500000 : ℝ) * z ^ 6 + (-76199339 / 62500 : ℝ) * z ^ 7 + (447695637 / 500000 : ℝ) * z ^ 8 + (-87316641 / 250000 : ℝ) * z ^ 9 + (29535491 / 500000 : ℝ) * z ^ 10 + (1683507 / 125000 : ℝ) * z ^ 11 + (-950739 / 100000 : ℝ) * z ^ 12 + (113341 / 50000 : ℝ) * z ^ 13 + (-41381 / 100000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 3 4 = a3Val z 0 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_2 z]

theorem a3Val_3_5 (z : ℝ) : a3Val z 3 5 = (113997 / 40000 : ℝ) + (-4590593 / 125000 : ℝ) * z + (214547123 / 1000000 : ℝ) * z ^ 2 + (-10909659 / 12500 : ℝ) * z ^ 3 + (513502373 / 200000 : ℝ) * z ^ 4 + (-141821859 / 25000 : ℝ) * z ^ 5 + (9208184783 / 1000000 : ℝ) * z ^ 6 + (-339392977 / 31250 : ℝ) * z ^ 7 + (9208184783 / 1000000 : ℝ) * z ^ 8 + (-141821859 / 25000 : ℝ) * z ^ 9 + (513502373 / 200000 : ℝ) * z ^ 10 + (-10909659 / 12500 : ℝ) * z ^ 11 + (214547123 / 1000000 : ℝ) * z ^ 12 + (-4590593 / 125000 : ℝ) * z ^ 13 + (113997 / 40000 : ℝ) * z ^ 14 := by
  exact a3Val_rep_10 z

theorem a3Val_3_6 (z : ℝ) : a3Val z 3 6 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 3 6 = a3Val z 1 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_7 z]

theorem a3Val_3_7 (z : ℝ) : a3Val z 3 7 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 3 7 = a3Val z 1 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_6 z]

theorem a3Val_4_0 (z : ℝ) : a3Val z 4 0 = (-72491 / 1000000 : ℝ) + (45633 / 250000 : ℝ) * z + (-336493 / 1000000 : ℝ) * z ^ 2 + (-315509 / 125000 : ℝ) * z ^ 3 + (23577401 / 1000000 : ℝ) * z ^ 4 + (-20996849 / 250000 : ℝ) * z ^ 5 + (188544927 / 1000000 : ℝ) * z ^ 6 + (-3048647 / 12500 : ℝ) * z ^ 7 + (188544927 / 1000000 : ℝ) * z ^ 8 + (-20996849 / 250000 : ℝ) * z ^ 9 + (23577401 / 1000000 : ℝ) * z ^ 10 + (-315509 / 125000 : ℝ) * z ^ 11 + (-336493 / 1000000 : ℝ) * z ^ 12 + (45633 / 250000 : ℝ) * z ^ 13 + (-72491 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 4 0 = a3Val z 0 0 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_0 z]

theorem a3Val_4_1 (z : ℝ) : a3Val z 4 1 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 4 1 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_4_2 (z : ℝ) : a3Val z 4 2 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 4 2 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_4_3 (z : ℝ) : a3Val z 4 3 = (-41381 / 100000 : ℝ) + (113341 / 50000 : ℝ) * z + (-950739 / 100000 : ℝ) * z ^ 2 + (1683507 / 125000 : ℝ) * z ^ 3 + (29535491 / 500000 : ℝ) * z ^ 4 + (-87316641 / 250000 : ℝ) * z ^ 5 + (447695637 / 500000 : ℝ) * z ^ 6 + (-76199339 / 62500 : ℝ) * z ^ 7 + (447695637 / 500000 : ℝ) * z ^ 8 + (-87316641 / 250000 : ℝ) * z ^ 9 + (29535491 / 500000 : ℝ) * z ^ 10 + (1683507 / 125000 : ℝ) * z ^ 11 + (-950739 / 100000 : ℝ) * z ^ 12 + (113341 / 50000 : ℝ) * z ^ 13 + (-41381 / 100000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 4 3 = a3Val z 0 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_2 z]

theorem a3Val_4_4 (z : ℝ) : a3Val z 4 4 = (-72491 / 1000000 : ℝ) + (45633 / 250000 : ℝ) * z + (-336493 / 1000000 : ℝ) * z ^ 2 + (-315509 / 125000 : ℝ) * z ^ 3 + (23577401 / 1000000 : ℝ) * z ^ 4 + (-20996849 / 250000 : ℝ) * z ^ 5 + (188544927 / 1000000 : ℝ) * z ^ 6 + (-3048647 / 12500 : ℝ) * z ^ 7 + (188544927 / 1000000 : ℝ) * z ^ 8 + (-20996849 / 250000 : ℝ) * z ^ 9 + (23577401 / 1000000 : ℝ) * z ^ 10 + (-315509 / 125000 : ℝ) * z ^ 11 + (-336493 / 1000000 : ℝ) * z ^ 12 + (45633 / 250000 : ℝ) * z ^ 13 + (-72491 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 4 4 = a3Val z 0 0 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_0 z]

theorem a3Val_4_5 (z : ℝ) : a3Val z 4 5 = (41381 / 100000 : ℝ) + (-113341 / 50000 : ℝ) * z + (950739 / 100000 : ℝ) * z ^ 2 + (-1683507 / 125000 : ℝ) * z ^ 3 + (-29535491 / 500000 : ℝ) * z ^ 4 + (87316641 / 250000 : ℝ) * z ^ 5 + (-447695637 / 500000 : ℝ) * z ^ 6 + (76199339 / 62500 : ℝ) * z ^ 7 + (-447695637 / 500000 : ℝ) * z ^ 8 + (87316641 / 250000 : ℝ) * z ^ 9 + (-29535491 / 500000 : ℝ) * z ^ 10 + (-1683507 / 125000 : ℝ) * z ^ 11 + (950739 / 100000 : ℝ) * z ^ 12 + (-113341 / 50000 : ℝ) * z ^ 13 + (41381 / 100000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 4 5 = a3Val z 0 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_3 z]

theorem a3Val_4_6 (z : ℝ) : a3Val z 4 6 = (-244689 / 1000000 : ℝ) + (325201 / 250000 : ℝ) * z + (-8276343 / 1000000 : ℝ) * z ^ 2 + (760183 / 25000 : ℝ) * z ^ 3 + (-88584933 / 1000000 : ℝ) * z ^ 4 + (47266239 / 250000 : ℝ) * z ^ 5 + (-295967763 / 1000000 : ℝ) * z ^ 6 + (21480629 / 62500 : ℝ) * z ^ 7 + (-295967763 / 1000000 : ℝ) * z ^ 8 + (47266239 / 250000 : ℝ) * z ^ 9 + (-88584933 / 1000000 : ℝ) * z ^ 10 + (760183 / 25000 : ℝ) * z ^ 11 + (-8276343 / 1000000 : ℝ) * z ^ 12 + (325201 / 250000 : ℝ) * z ^ 13 + (-244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 4 6 = a3Val z 0 6 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_4 z]

theorem a3Val_4_7 (z : ℝ) : a3Val z 4 7 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 4 7 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_5_0 (z : ℝ) : a3Val z 5 0 = (41381 / 100000 : ℝ) + (-113341 / 50000 : ℝ) * z + (950739 / 100000 : ℝ) * z ^ 2 + (-1683507 / 125000 : ℝ) * z ^ 3 + (-29535491 / 500000 : ℝ) * z ^ 4 + (87316641 / 250000 : ℝ) * z ^ 5 + (-447695637 / 500000 : ℝ) * z ^ 6 + (76199339 / 62500 : ℝ) * z ^ 7 + (-447695637 / 500000 : ℝ) * z ^ 8 + (87316641 / 250000 : ℝ) * z ^ 9 + (-29535491 / 500000 : ℝ) * z ^ 10 + (-1683507 / 125000 : ℝ) * z ^ 11 + (950739 / 100000 : ℝ) * z ^ 12 + (-113341 / 50000 : ℝ) * z ^ 13 + (41381 / 100000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 5 0 = a3Val z 0 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_3 z]

theorem a3Val_5_1 (z : ℝ) : a3Val z 5 1 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 5 1 = a3Val z 1 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_7 z]

theorem a3Val_5_2 (z : ℝ) : a3Val z 5 2 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 5 2 = a3Val z 1 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_7 z]

theorem a3Val_5_3 (z : ℝ) : a3Val z 5 3 = (113997 / 40000 : ℝ) + (-4590593 / 125000 : ℝ) * z + (214547123 / 1000000 : ℝ) * z ^ 2 + (-10909659 / 12500 : ℝ) * z ^ 3 + (513502373 / 200000 : ℝ) * z ^ 4 + (-141821859 / 25000 : ℝ) * z ^ 5 + (9208184783 / 1000000 : ℝ) * z ^ 6 + (-339392977 / 31250 : ℝ) * z ^ 7 + (9208184783 / 1000000 : ℝ) * z ^ 8 + (-141821859 / 25000 : ℝ) * z ^ 9 + (513502373 / 200000 : ℝ) * z ^ 10 + (-10909659 / 12500 : ℝ) * z ^ 11 + (214547123 / 1000000 : ℝ) * z ^ 12 + (-4590593 / 125000 : ℝ) * z ^ 13 + (113997 / 40000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 5 3 = a3Val z 3 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_10 z]

theorem a3Val_5_4 (z : ℝ) : a3Val z 5 4 = (41381 / 100000 : ℝ) + (-113341 / 50000 : ℝ) * z + (950739 / 100000 : ℝ) * z ^ 2 + (-1683507 / 125000 : ℝ) * z ^ 3 + (-29535491 / 500000 : ℝ) * z ^ 4 + (87316641 / 250000 : ℝ) * z ^ 5 + (-447695637 / 500000 : ℝ) * z ^ 6 + (76199339 / 62500 : ℝ) * z ^ 7 + (-447695637 / 500000 : ℝ) * z ^ 8 + (87316641 / 250000 : ℝ) * z ^ 9 + (-29535491 / 500000 : ℝ) * z ^ 10 + (-1683507 / 125000 : ℝ) * z ^ 11 + (950739 / 100000 : ℝ) * z ^ 12 + (-113341 / 50000 : ℝ) * z ^ 13 + (41381 / 100000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 5 4 = a3Val z 0 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_3 z]

theorem a3Val_5_5 (z : ℝ) : a3Val z 5 5 = (-113997 / 40000 : ℝ) + (4590593 / 125000 : ℝ) * z + (-214547123 / 1000000 : ℝ) * z ^ 2 + (10909659 / 12500 : ℝ) * z ^ 3 + (-513502373 / 200000 : ℝ) * z ^ 4 + (141821859 / 25000 : ℝ) * z ^ 5 + (-9208184783 / 1000000 : ℝ) * z ^ 6 + (339392977 / 31250 : ℝ) * z ^ 7 + (-9208184783 / 1000000 : ℝ) * z ^ 8 + (141821859 / 25000 : ℝ) * z ^ 9 + (-513502373 / 200000 : ℝ) * z ^ 10 + (10909659 / 12500 : ℝ) * z ^ 11 + (-214547123 / 1000000 : ℝ) * z ^ 12 + (4590593 / 125000 : ℝ) * z ^ 13 + (-113997 / 40000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 5 5 = a3Val z 3 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_9 z]

theorem a3Val_5_6 (z : ℝ) : a3Val z 5 6 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 5 6 = a3Val z 1 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_6 z]

theorem a3Val_5_7 (z : ℝ) : a3Val z 5 7 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 5 7 = a3Val z 1 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_7 z]

theorem a3Val_6_0 (z : ℝ) : a3Val z 6 0 = (-244689 / 1000000 : ℝ) + (325201 / 250000 : ℝ) * z + (-8276343 / 1000000 : ℝ) * z ^ 2 + (760183 / 25000 : ℝ) * z ^ 3 + (-88584933 / 1000000 : ℝ) * z ^ 4 + (47266239 / 250000 : ℝ) * z ^ 5 + (-295967763 / 1000000 : ℝ) * z ^ 6 + (21480629 / 62500 : ℝ) * z ^ 7 + (-295967763 / 1000000 : ℝ) * z ^ 8 + (47266239 / 250000 : ℝ) * z ^ 9 + (-88584933 / 1000000 : ℝ) * z ^ 10 + (760183 / 25000 : ℝ) * z ^ 11 + (-8276343 / 1000000 : ℝ) * z ^ 12 + (325201 / 250000 : ℝ) * z ^ 13 + (-244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 6 0 = a3Val z 0 6 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_4 z]

theorem a3Val_6_1 (z : ℝ) : a3Val z 6 1 = (817031 / 1000000 : ℝ) + (-455201 / 50000 : ℝ) * z + (51183697 / 1000000 : ℝ) * z ^ 2 + (-24640143 / 125000 : ℝ) * z ^ 3 + (551993139 / 1000000 : ℝ) * z ^ 4 + (-57104367 / 50000 : ℝ) * z ^ 5 + (1744896181 / 1000000 : ℝ) * z ^ 6 + (-124699289 / 62500 : ℝ) * z ^ 7 + (1744896181 / 1000000 : ℝ) * z ^ 8 + (-57104367 / 50000 : ℝ) * z ^ 9 + (551993139 / 1000000 : ℝ) * z ^ 10 + (-24640143 / 125000 : ℝ) * z ^ 11 + (51183697 / 1000000 : ℝ) * z ^ 12 + (-455201 / 50000 : ℝ) * z ^ 13 + (817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 6 1 = a3Val z 1 6 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_8 z]

theorem a3Val_6_2 (z : ℝ) : a3Val z 6 2 = (817031 / 1000000 : ℝ) + (-455201 / 50000 : ℝ) * z + (51183697 / 1000000 : ℝ) * z ^ 2 + (-24640143 / 125000 : ℝ) * z ^ 3 + (551993139 / 1000000 : ℝ) * z ^ 4 + (-57104367 / 50000 : ℝ) * z ^ 5 + (1744896181 / 1000000 : ℝ) * z ^ 6 + (-124699289 / 62500 : ℝ) * z ^ 7 + (1744896181 / 1000000 : ℝ) * z ^ 8 + (-57104367 / 50000 : ℝ) * z ^ 9 + (551993139 / 1000000 : ℝ) * z ^ 10 + (-24640143 / 125000 : ℝ) * z ^ 11 + (51183697 / 1000000 : ℝ) * z ^ 12 + (-455201 / 50000 : ℝ) * z ^ 13 + (817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 6 2 = a3Val z 1 6 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_8 z]

theorem a3Val_6_3 (z : ℝ) : a3Val z 6 3 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 6 3 = a3Val z 1 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_7 z]

theorem a3Val_6_4 (z : ℝ) : a3Val z 6 4 = (-244689 / 1000000 : ℝ) + (325201 / 250000 : ℝ) * z + (-8276343 / 1000000 : ℝ) * z ^ 2 + (760183 / 25000 : ℝ) * z ^ 3 + (-88584933 / 1000000 : ℝ) * z ^ 4 + (47266239 / 250000 : ℝ) * z ^ 5 + (-295967763 / 1000000 : ℝ) * z ^ 6 + (21480629 / 62500 : ℝ) * z ^ 7 + (-295967763 / 1000000 : ℝ) * z ^ 8 + (47266239 / 250000 : ℝ) * z ^ 9 + (-88584933 / 1000000 : ℝ) * z ^ 10 + (760183 / 25000 : ℝ) * z ^ 11 + (-8276343 / 1000000 : ℝ) * z ^ 12 + (325201 / 250000 : ℝ) * z ^ 13 + (-244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 6 4 = a3Val z 0 6 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_4 z]

theorem a3Val_6_5 (z : ℝ) : a3Val z 6 5 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 6 5 = a3Val z 1 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_6 z]

theorem a3Val_6_6 (z : ℝ) : a3Val z 6 6 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 6 6 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem a3Val_6_7 (z : ℝ) : a3Val z 6 7 = (817031 / 1000000 : ℝ) + (-455201 / 50000 : ℝ) * z + (51183697 / 1000000 : ℝ) * z ^ 2 + (-24640143 / 125000 : ℝ) * z ^ 3 + (551993139 / 1000000 : ℝ) * z ^ 4 + (-57104367 / 50000 : ℝ) * z ^ 5 + (1744896181 / 1000000 : ℝ) * z ^ 6 + (-124699289 / 62500 : ℝ) * z ^ 7 + (1744896181 / 1000000 : ℝ) * z ^ 8 + (-57104367 / 50000 : ℝ) * z ^ 9 + (551993139 / 1000000 : ℝ) * z ^ 10 + (-24640143 / 125000 : ℝ) * z ^ 11 + (51183697 / 1000000 : ℝ) * z ^ 12 + (-455201 / 50000 : ℝ) * z ^ 13 + (817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 6 7 = a3Val z 1 6 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_8 z]

theorem a3Val_7_0 (z : ℝ) : a3Val z 7 0 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 7 0 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_7_1 (z : ℝ) : a3Val z 7 1 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 7 1 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem a3Val_7_2 (z : ℝ) : a3Val z 7 2 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 7 2 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem a3Val_7_3 (z : ℝ) : a3Val z 7 3 = (787209 / 500000 : ℝ) + (-4735297 / 250000 : ℝ) * z + (56876407 / 500000 : ℝ) * z ^ 2 + (-59935979 / 125000 : ℝ) * z ^ 3 + (747096661 / 500000 : ℝ) * z ^ 4 + (-866952463 / 250000 : ℝ) * z ^ 5 + (2920337643 / 500000 : ℝ) * z ^ 6 + (-435605053 / 62500 : ℝ) * z ^ 7 + (2920337643 / 500000 : ℝ) * z ^ 8 + (-866952463 / 250000 : ℝ) * z ^ 9 + (747096661 / 500000 : ℝ) * z ^ 10 + (-59935979 / 125000 : ℝ) * z ^ 11 + (56876407 / 500000 : ℝ) * z ^ 12 + (-4735297 / 250000 : ℝ) * z ^ 13 + (787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 7 3 = a3Val z 1 3 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_6 z]

theorem a3Val_7_4 (z : ℝ) : a3Val z 7 4 = (244689 / 1000000 : ℝ) + (-325201 / 250000 : ℝ) * z + (8276343 / 1000000 : ℝ) * z ^ 2 + (-760183 / 25000 : ℝ) * z ^ 3 + (88584933 / 1000000 : ℝ) * z ^ 4 + (-47266239 / 250000 : ℝ) * z ^ 5 + (295967763 / 1000000 : ℝ) * z ^ 6 + (-21480629 / 62500 : ℝ) * z ^ 7 + (295967763 / 1000000 : ℝ) * z ^ 8 + (-47266239 / 250000 : ℝ) * z ^ 9 + (88584933 / 1000000 : ℝ) * z ^ 10 + (-760183 / 25000 : ℝ) * z ^ 11 + (8276343 / 1000000 : ℝ) * z ^ 12 + (-325201 / 250000 : ℝ) * z ^ 13 + (244689 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 7 4 = a3Val z 0 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_1 z]

theorem a3Val_7_5 (z : ℝ) : a3Val z 7 5 = (-787209 / 500000 : ℝ) + (4735297 / 250000 : ℝ) * z + (-56876407 / 500000 : ℝ) * z ^ 2 + (59935979 / 125000 : ℝ) * z ^ 3 + (-747096661 / 500000 : ℝ) * z ^ 4 + (866952463 / 250000 : ℝ) * z ^ 5 + (-2920337643 / 500000 : ℝ) * z ^ 6 + (435605053 / 62500 : ℝ) * z ^ 7 + (-2920337643 / 500000 : ℝ) * z ^ 8 + (866952463 / 250000 : ℝ) * z ^ 9 + (-747096661 / 500000 : ℝ) * z ^ 10 + (59935979 / 125000 : ℝ) * z ^ 11 + (-56876407 / 500000 : ℝ) * z ^ 12 + (4735297 / 250000 : ℝ) * z ^ 13 + (-787209 / 500000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 7 5 = a3Val z 1 5 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_7 z]

theorem a3Val_7_6 (z : ℝ) : a3Val z 7 6 = (817031 / 1000000 : ℝ) + (-455201 / 50000 : ℝ) * z + (51183697 / 1000000 : ℝ) * z ^ 2 + (-24640143 / 125000 : ℝ) * z ^ 3 + (551993139 / 1000000 : ℝ) * z ^ 4 + (-57104367 / 50000 : ℝ) * z ^ 5 + (1744896181 / 1000000 : ℝ) * z ^ 6 + (-124699289 / 62500 : ℝ) * z ^ 7 + (1744896181 / 1000000 : ℝ) * z ^ 8 + (-57104367 / 50000 : ℝ) * z ^ 9 + (551993139 / 1000000 : ℝ) * z ^ 10 + (-24640143 / 125000 : ℝ) * z ^ 11 + (51183697 / 1000000 : ℝ) * z ^ 12 + (-455201 / 50000 : ℝ) * z ^ 13 + (817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 7 6 = a3Val z 1 6 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_8 z]

theorem a3Val_7_7 (z : ℝ) : a3Val z 7 7 = (-817031 / 1000000 : ℝ) + (455201 / 50000 : ℝ) * z + (-51183697 / 1000000 : ℝ) * z ^ 2 + (24640143 / 125000 : ℝ) * z ^ 3 + (-551993139 / 1000000 : ℝ) * z ^ 4 + (57104367 / 50000 : ℝ) * z ^ 5 + (-1744896181 / 1000000 : ℝ) * z ^ 6 + (124699289 / 62500 : ℝ) * z ^ 7 + (-1744896181 / 1000000 : ℝ) * z ^ 8 + (57104367 / 50000 : ℝ) * z ^ 9 + (-551993139 / 1000000 : ℝ) * z ^ 10 + (24640143 / 125000 : ℝ) * z ^ 11 + (-51183697 / 1000000 : ℝ) * z ^ 12 + (455201 / 50000 : ℝ) * z ^ 13 + (-817031 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a3Val z 7 7 = a3Val z 1 1 := by
    unfold a3Val c3Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a3Val_rep_5 z]

theorem b3Val_3_0 (z : ℝ) : b3Val z 3 0 = (113341 / 100000 : ℝ) + (-41317 / 6250 : ℝ) * z + (3867287 / 500000 : ℝ) * z ^ 2 + (2530701 / 15625 : ℝ) * z ^ 3 + (-93403839 / 100000 : ℝ) * z ^ 4 + (17049813 / 6250 : ℝ) * z ^ 5 + (-2288371277 / 500000 : ℝ) * z ^ 6 + (79981078 / 15625 : ℝ) * z ^ 7 + (-2288371277 / 500000 : ℝ) * z ^ 8 + (17049813 / 6250 : ℝ) * z ^ 9 + (-93403839 / 100000 : ℝ) * z ^ 10 + (2530701 / 15625 : ℝ) * z ^ 11 + (3867287 / 500000 : ℝ) * z ^ 12 + (-41317 / 6250 : ℝ) * z ^ 13 + (113341 / 100000 : ℝ) * z ^ 14 := by
  unfold b3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 0 0 : ℚ) = (-27071 / 250000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 0 0 : ℚ) = (214281 / 1000000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 0 0 : ℚ) = (33713 / 1000000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 0 0 : ℚ) = (59857 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 0 0 : ℚ) = (-72843 / 1000000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 0 0 : ℚ) = (-2577 / 100000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 0 0 : ℚ) = (-48439 / 1000000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 0 0 : ℚ) = (-30411 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b3Val_3_1 (z : ℝ) : b3Val z 3 1 = (-4735297 / 500000 : ℝ) + (6420743 / 62500 : ℝ) * z + (-307527607 / 500000 : ℝ) * z ^ 2 + (78479173 / 31250 : ℝ) * z ^ 3 + (-3621755397 / 500000 : ℝ) * z ^ 4 + (929266409 / 62500 : ℝ) * z ^ 5 + (-11032295491 / 500000 : ℝ) * z ^ 6 + (389364403 / 15625 : ℝ) * z ^ 7 + (-11032295491 / 500000 : ℝ) * z ^ 8 + (929266409 / 62500 : ℝ) * z ^ 9 + (-3621755397 / 500000 : ℝ) * z ^ 10 + (78479173 / 31250 : ℝ) * z ^ 11 + (-307527607 / 500000 : ℝ) * z ^ 12 + (6420743 / 62500 : ℝ) * z ^ 13 + (-4735297 / 500000 : ℝ) * z ^ 14 := by
  unfold b3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 1 0 : ℚ) = (-25911 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 1 0 : ℚ) = (-48017 / 200000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 1 0 : ℚ) = (58747 / 125000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 1 0 : ℚ) = (-79573 / 200000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 1 0 : ℚ) = (138297 / 500000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 1 0 : ℚ) = (-97863 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 1 0 : ℚ) = (932 / 15625 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 1 0 : ℚ) = (-29149 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b3Val_3_2 (z : ℝ) : b3Val z 3 2 = (-4735297 / 500000 : ℝ) + (6420743 / 62500 : ℝ) * z + (-307527607 / 500000 : ℝ) * z ^ 2 + (78479173 / 31250 : ℝ) * z ^ 3 + (-3621755397 / 500000 : ℝ) * z ^ 4 + (929266409 / 62500 : ℝ) * z ^ 5 + (-11032295491 / 500000 : ℝ) * z ^ 6 + (389364403 / 15625 : ℝ) * z ^ 7 + (-11032295491 / 500000 : ℝ) * z ^ 8 + (929266409 / 62500 : ℝ) * z ^ 9 + (-3621755397 / 500000 : ℝ) * z ^ 10 + (78479173 / 31250 : ℝ) * z ^ 11 + (-307527607 / 500000 : ℝ) * z ^ 12 + (6420743 / 62500 : ℝ) * z ^ 13 + (-4735297 / 500000 : ℝ) * z ^ 14 := by
  unfold b3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 2 0 : ℚ) = (-25911 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 2 0 : ℚ) = (-48017 / 200000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 2 0 : ℚ) = (58747 / 125000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 2 0 : ℚ) = (-79573 / 200000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 2 0 : ℚ) = (138297 / 500000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 2 0 : ℚ) = (-97863 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 2 0 : ℚ) = (932 / 15625 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 2 0 : ℚ) = (-29149 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b3Val_3_4 (z : ℝ) : b3Val z 3 4 = (113341 / 100000 : ℝ) + (-41317 / 6250 : ℝ) * z + (3867287 / 500000 : ℝ) * z ^ 2 + (2530701 / 15625 : ℝ) * z ^ 3 + (-93403839 / 100000 : ℝ) * z ^ 4 + (17049813 / 6250 : ℝ) * z ^ 5 + (-2288371277 / 500000 : ℝ) * z ^ 6 + (79981078 / 15625 : ℝ) * z ^ 7 + (-2288371277 / 500000 : ℝ) * z ^ 8 + (17049813 / 6250 : ℝ) * z ^ 9 + (-93403839 / 100000 : ℝ) * z ^ 10 + (2530701 / 15625 : ℝ) * z ^ 11 + (3867287 / 500000 : ℝ) * z ^ 12 + (-41317 / 6250 : ℝ) * z ^ 13 + (113341 / 100000 : ℝ) * z ^ 14 := by
  unfold b3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 4 0 : ℚ) = (-27071 / 250000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 4 0 : ℚ) = (214281 / 1000000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 4 0 : ℚ) = (33713 / 1000000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 4 0 : ℚ) = (59857 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 4 0 : ℚ) = (-72843 / 1000000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 4 0 : ℚ) = (-2577 / 100000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 4 0 : ℚ) = (-48439 / 1000000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 4 0 : ℚ) = (-30411 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b3Val_3_5 (z : ℝ) : b3Val z 3 5 = (-4590593 / 250000 : ℝ) + (12162353 / 62500 : ℝ) * z + (-276793247 / 250000 : ℝ) * z ^ 2 + (132404259 / 31250 : ℝ) * z ^ 3 + (-2889889293 / 250000 : ℝ) * z ^ 4 + (1429479519 / 62500 : ℝ) * z ^ 5 + (-8356392979 / 250000 : ℝ) * z ^ 6 + (588416677 / 15625 : ℝ) * z ^ 7 + (-8356392979 / 250000 : ℝ) * z ^ 8 + (1429479519 / 62500 : ℝ) * z ^ 9 + (-2889889293 / 250000 : ℝ) * z ^ 10 + (132404259 / 31250 : ℝ) * z ^ 11 + (-276793247 / 250000 : ℝ) * z ^ 12 + (12162353 / 62500 : ℝ) * z ^ 13 + (-4590593 / 250000 : ℝ) * z ^ 14 := by
  unfold b3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 5 0 : ℚ) = (-134731 / 500000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 5 0 : ℚ) = (-486087 / 1000000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 5 0 : ℚ) = (431311 / 500000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 5 0 : ℚ) = (-792249 / 1000000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 5 0 : ℚ) = (112287 / 200000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 5 0 : ℚ) = (-1419 / 6250 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 5 0 : ℚ) = (11751 / 100000 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 5 0 : ℚ) = (-18111 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b3Val_3_6 (z : ℝ) : b3Val z 3 6 = (4735297 / 500000 : ℝ) + (-6420743 / 62500 : ℝ) * z + (307527607 / 500000 : ℝ) * z ^ 2 + (-78479173 / 31250 : ℝ) * z ^ 3 + (3621755397 / 500000 : ℝ) * z ^ 4 + (-929266409 / 62500 : ℝ) * z ^ 5 + (11032295491 / 500000 : ℝ) * z ^ 6 + (-389364403 / 15625 : ℝ) * z ^ 7 + (11032295491 / 500000 : ℝ) * z ^ 8 + (-929266409 / 62500 : ℝ) * z ^ 9 + (3621755397 / 500000 : ℝ) * z ^ 10 + (-78479173 / 31250 : ℝ) * z ^ 11 + (307527607 / 500000 : ℝ) * z ^ 12 + (-6420743 / 62500 : ℝ) * z ^ 13 + (4735297 / 500000 : ℝ) * z ^ 14 := by
  unfold b3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 6 0 : ℚ) = (25911 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 6 0 : ℚ) = (48017 / 200000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 6 0 : ℚ) = (-58747 / 125000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 6 0 : ℚ) = (79573 / 200000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 6 0 : ℚ) = (-138297 / 500000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 6 0 : ℚ) = (97863 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 6 0 : ℚ) = (-932 / 15625 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 6 0 : ℚ) = (29149 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b3Val_3_7 (z : ℝ) : b3Val z 3 7 = (-4735297 / 500000 : ℝ) + (6420743 / 62500 : ℝ) * z + (-307527607 / 500000 : ℝ) * z ^ 2 + (78479173 / 31250 : ℝ) * z ^ 3 + (-3621755397 / 500000 : ℝ) * z ^ 4 + (929266409 / 62500 : ℝ) * z ^ 5 + (-11032295491 / 500000 : ℝ) * z ^ 6 + (389364403 / 15625 : ℝ) * z ^ 7 + (-11032295491 / 500000 : ℝ) * z ^ 8 + (929266409 / 62500 : ℝ) * z ^ 9 + (-3621755397 / 500000 : ℝ) * z ^ 10 + (78479173 / 31250 : ℝ) * z ^ 11 + (-307527607 / 500000 : ℝ) * z ^ 12 + (6420743 / 62500 : ℝ) * z ^ 13 + (-4735297 / 500000 : ℝ) * z ^ 14 := by
  unfold b3Val c3Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw3L.getD 0 []).getD 3 []).getD 7 0 : ℚ) = (-25911 / 1000000 : ℚ) := rfl
  have h1 : (((raw3L.getD 1 []).getD 3 []).getD 7 0 : ℚ) = (-48017 / 200000 : ℚ) := rfl
  have h2 : (((raw3L.getD 2 []).getD 3 []).getD 7 0 : ℚ) = (58747 / 125000 : ℚ) := rfl
  have h3 : (((raw3L.getD 3 []).getD 3 []).getD 7 0 : ℚ) = (-79573 / 200000 : ℚ) := rfl
  have h4 : (((raw3L.getD 4 []).getD 3 []).getD 7 0 : ℚ) = (138297 / 500000 : ℚ) := rfl
  have h5 : (((raw3L.getD 5 []).getD 3 []).getD 7 0 : ℚ) = (-97863 / 1000000 : ℚ) := rfl
  have h6 : (((raw3L.getD 6 []).getD 3 []).getD 7 0 : ℚ) = (932 / 15625 : ℚ) := rfl
  have h7 : (((raw3L.getD 7 []).getD 3 []).getD 7 0 : ℚ) = (-29149 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem pget_3_0 : B557.pget B557.P_g3 3 0 = (0 : ℤ) :: (0 : ℤ) :: (-288345704670000000 : ℤ) :: (2369304065610000000 : ℤ) :: (-18969970319093256324 : ℤ) :: (135349351258015513008 : ℤ) :: (-901803834523562481136 : ℤ) :: (5813307258463686291216 : ℤ) :: (-29974029680523132644152 : ℤ) :: (126918638186180762321808 : ℤ) :: (-427308919408830517455472 : ℤ) :: (1150126594523122601845040 : ℤ) :: (-2341725058863832568262708 : ℤ) :: (3037383523265247051174720 : ℤ) :: (411252546538165994088384 : ℤ) :: (-15908778441175802242871744 : ℤ) :: (54114710470079451148106592 : ℤ) :: (-120930469278418831382988480 : ℤ) :: (202680967513013569520822080 : ℤ) :: (-256239175637078130215834432 : ℤ) :: (218168980498971439720699064 : ℤ) :: (-46607381495166228010512736 : ℤ) :: (-228910528366735403355577120 : ℤ) :: (492790434329685284525061600 : ℤ) :: (-602353196639106901400078416 : ℤ) :: (492790434329685284525061600 : ℤ) :: (-228910528366735403355577120 : ℤ) :: (-46607381495166228010512736 : ℤ) :: (218168980498971439720699064 : ℤ) :: (-256239175637078130215834432 : ℤ) :: (202680967513013569520822080 : ℤ) :: (-120930469278418831382988480 : ℤ) :: (54114710470079451148106592 : ℤ) :: (-15908778441175802242871744 : ℤ) :: (411252546538165994088384 : ℤ) :: (3037383523265247051174720 : ℤ) :: (-2341725058863832568262708 : ℤ) :: (1150126594523122601845040 : ℤ) :: (-427308919408830517455472 : ℤ) :: (126918638186180762321808 : ℤ) :: (-29974029680523132644152 : ℤ) :: (5813307258463686291216 : ℤ) :: (-901803834523562481136 : ℤ) :: (135349351258015513008 : ℤ) :: (-18969970319093256324 : ℤ) :: (2369304065610000000 : ℤ) :: (-288345704670000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: ([] : List ℤ) := by decide

theorem pev_3_0 (z : ℝ) :
    B557.pev (B557.pget B557.P_g3 3 0) z = (-288345704670000000 : ℝ) * z ^ 2 + (2369304065610000000 : ℝ) * z ^ 3 + (-18969970319093256324 : ℝ) * z ^ 4 + (135349351258015513008 : ℝ) * z ^ 5 + (-901803834523562481136 : ℝ) * z ^ 6 + (5813307258463686291216 : ℝ) * z ^ 7 + (-29974029680523132644152 : ℝ) * z ^ 8 + (126918638186180762321808 : ℝ) * z ^ 9 + (-427308919408830517455472 : ℝ) * z ^ 10 + (1150126594523122601845040 : ℝ) * z ^ 11 + (-2341725058863832568262708 : ℝ) * z ^ 12 + (3037383523265247051174720 : ℝ) * z ^ 13 + (411252546538165994088384 : ℝ) * z ^ 14 + (-15908778441175802242871744 : ℝ) * z ^ 15 + (54114710470079451148106592 : ℝ) * z ^ 16 + (-120930469278418831382988480 : ℝ) * z ^ 17 + (202680967513013569520822080 : ℝ) * z ^ 18 + (-256239175637078130215834432 : ℝ) * z ^ 19 + (218168980498971439720699064 : ℝ) * z ^ 20 + (-46607381495166228010512736 : ℝ) * z ^ 21 + (-228910528366735403355577120 : ℝ) * z ^ 22 + (492790434329685284525061600 : ℝ) * z ^ 23 + (-602353196639106901400078416 : ℝ) * z ^ 24 + (492790434329685284525061600 : ℝ) * z ^ 25 + (-228910528366735403355577120 : ℝ) * z ^ 26 + (-46607381495166228010512736 : ℝ) * z ^ 27 + (218168980498971439720699064 : ℝ) * z ^ 28 + (-256239175637078130215834432 : ℝ) * z ^ 29 + (202680967513013569520822080 : ℝ) * z ^ 30 + (-120930469278418831382988480 : ℝ) * z ^ 31 + (54114710470079451148106592 : ℝ) * z ^ 32 + (-15908778441175802242871744 : ℝ) * z ^ 33 + (411252546538165994088384 : ℝ) * z ^ 34 + (3037383523265247051174720 : ℝ) * z ^ 35 + (-2341725058863832568262708 : ℝ) * z ^ 36 + (1150126594523122601845040 : ℝ) * z ^ 37 + (-427308919408830517455472 : ℝ) * z ^ 38 + (126918638186180762321808 : ℝ) * z ^ 39 + (-29974029680523132644152 : ℝ) * z ^ 40 + (5813307258463686291216 : ℝ) * z ^ 41 + (-901803834523562481136 : ℝ) * z ^ 42 + (135349351258015513008 : ℝ) * z ^ 43 + (-18969970319093256324 : ℝ) * z ^ 44 + (2369304065610000000 : ℝ) * z ^ 45 + (-288345704670000000 : ℝ) * z ^ 46 := by
  rw [pget_3_0]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_18_3 (z : ℝ) :
    Q_of z (Fin.castAdd 24 18) (Fin.castAdd 24 3) =
      ((-288345704670000000 : ℝ) * z ^ 2 + (2369304065610000000 : ℝ) * z ^ 3 + (-18969970319093256324 : ℝ) * z ^ 4 + (135349351258015513008 : ℝ) * z ^ 5 + (-901803834523562481136 : ℝ) * z ^ 6 + (5813307258463686291216 : ℝ) * z ^ 7 + (-29974029680523132644152 : ℝ) * z ^ 8 + (126918638186180762321808 : ℝ) * z ^ 9 + (-427308919408830517455472 : ℝ) * z ^ 10 + (1150126594523122601845040 : ℝ) * z ^ 11 + (-2341725058863832568262708 : ℝ) * z ^ 12 + (3037383523265247051174720 : ℝ) * z ^ 13 + (411252546538165994088384 : ℝ) * z ^ 14 + (-15908778441175802242871744 : ℝ) * z ^ 15 + (54114710470079451148106592 : ℝ) * z ^ 16 + (-120930469278418831382988480 : ℝ) * z ^ 17 + (202680967513013569520822080 : ℝ) * z ^ 18 + (-256239175637078130215834432 : ℝ) * z ^ 19 + (218168980498971439720699064 : ℝ) * z ^ 20 + (-46607381495166228010512736 : ℝ) * z ^ 21 + (-228910528366735403355577120 : ℝ) * z ^ 22 + (492790434329685284525061600 : ℝ) * z ^ 23 + (-602353196639106901400078416 : ℝ) * z ^ 24 + (492790434329685284525061600 : ℝ) * z ^ 25 + (-228910528366735403355577120 : ℝ) * z ^ 26 + (-46607381495166228010512736 : ℝ) * z ^ 27 + (218168980498971439720699064 : ℝ) * z ^ 28 + (-256239175637078130215834432 : ℝ) * z ^ 29 + (202680967513013569520822080 : ℝ) * z ^ 30 + (-120930469278418831382988480 : ℝ) * z ^ 31 + (54114710470079451148106592 : ℝ) * z ^ 32 + (-15908778441175802242871744 : ℝ) * z ^ 33 + (411252546538165994088384 : ℝ) * z ^ 34 + (3037383523265247051174720 : ℝ) * z ^ 35 + (-2341725058863832568262708 : ℝ) * z ^ 36 + (1150126594523122601845040 : ℝ) * z ^ 37 + (-427308919408830517455472 : ℝ) * z ^ 38 + (126918638186180762321808 : ℝ) * z ^ 39 + (-29974029680523132644152 : ℝ) * z ^ 40 + (5813307258463686291216 : ℝ) * z ^ 41 + (-901803834523562481136 : ℝ) * z ^ 42 + (135349351258015513008 : ℝ) * z ^ 43 + (-18969970319093256324 : ℝ) * z ^ 44 + (2369304065610000000 : ℝ) * z ^ 45 + (-288345704670000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj3 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
  rw [Q_collapse z (Fin.castAdd 24 18) (Fin.castAdd 24 3) row18_mem_idxL3 hj3,
      row18_idxOf_idxL3, hqj]
  change B557.pev (B557.pget B557.P_g3 3 0) z / 9677875000000000 = _
  rw [pev_3_0 z]

theorem entry_18_3 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    Q_of z (Fin.castAdd 24 18) (Fin.castAdd 24 3) =
      Pclear_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 3) := by
  have hj3 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
  have h5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by
    unfold idxL; decide
  have hA18 : A48_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 3) = a3Val z 3 0 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hA33 : A48_of z raw (Fin.natAdd 24 9) (Fin.castAdd 24 3) = a3Val z 5 0 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ h5.1 hj3, h5.2, hqj]
  have hB18 : B48_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 3) = b3Val z 3 0 := by
    rw [B48_of_eq_b3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.castAdd 24 18) (Fin.castAdd 24 3) = a3Val z 3 0 + a3Val z 5 0 := by
    rw [Lambda_mul_row18, hA18, hA33]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.castAdd 24 18) (Fin.castAdd 24 3) =
      a3Val z 3 0 * a3Val z 0 0 + a3Val z 3 1 * a3Val z 1 0 +
      a3Val z 3 2 * a3Val z 2 0 + a3Val z 3 3 * a3Val z 3 0 +
      a3Val z 3 4 * a3Val z 4 0 + a3Val z 3 5 * a3Val z 5 0 +
      a3Val z 3 6 * a3Val z 6 0 + a3Val z 3 7 * a3Val z 7 0 := by
    have hm0 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
    have hm1 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
    have hm2 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
    have hm3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := ⟨row18_mem_idxL3, row18_idxOf_idxL3⟩
    have hm4 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
    have hm5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
    have hm6 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
    have hm7 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
    rw [A48_of_mul_row18 z raw hraw3 (A48_of z raw) (Fin.castAdd 24 3),
        A48_of_eq_a3Val z raw hraw3 _ _ hm0.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm1.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm2.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm3.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm4.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm5.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm6.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm7.1 hj3,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2]
  rw [Q_of_18_3 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN_rr, CPhysUnit557ModeBlockCompression275.mode_square_rr, CPhysUnit557DenseRows14Polynomial279.gg_18,
    Lambda_row_18, rhoL_term4_rr, rhoL_term5_rr,
    hA18, hB18, hLA, A48_Lambda_row18_3 z raw hraw3, hAA,
    Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a3Val_3_0, a3Val_3_1, a3Val_3_2, a3Val_3_3, a3Val_3_4, a3Val_3_5, a3Val_3_6, a3Val_3_7, a3Val_0_0, a3Val_1_0, a3Val_2_0, a3Val_4_0, a3Val_5_0, a3Val_6_0, a3Val_7_0, b3Val_3_0, αL, δL]
  ring

theorem pget_3_1 : B557.pget B557.P_g3 3 1 = (174201750000000000 : ℤ) :: (0 : ℤ) :: (6671521483326000000 : ℤ) :: (-19797528580074000000 : ℤ) :: (247437294417096069096 : ℤ) :: (-1402761000709760431608 : ℤ) :: (10443515887600292065824 : ℤ) :: (-62769108022916042992968 : ℤ) :: (348682264753216509527600 : ℤ) :: (-1648136006306391244361992 : ℤ) :: (6773904445545718217303840 : ℤ) :: (-24036083750312160987557944 : ℤ) :: (74287447158763338654953928 : ℤ) :: (-200228709971965847558266080 : ℤ) :: (471849496728797453327677952 : ℤ) :: (-970239691344126771835490464 : ℤ) :: (1731691312717584530953536064 : ℤ) :: (-2648274890815417717783241504 : ℤ) :: (3377022759269984929358955904 : ℤ) :: (-3360446151901210148680536800 : ℤ) :: (2057659314314475269763470928 : ℤ) :: (653739958976932356603243632 : ℤ) :: (-4151680289253921297597916224 : ℤ) :: (7156105570314713375171635728 : ℤ) :: (-8345598553754790948443289824 : ℤ) :: (7156105570314713375171635728 : ℤ) :: (-4151680289253921297597916224 : ℤ) :: (653739958976932356603243632 : ℤ) :: (2057659314314475269763470928 : ℤ) :: (-3360446151901210148680536800 : ℤ) :: (3377022759269984929358955904 : ℤ) :: (-2648274890815417717783241504 : ℤ) :: (1731691312717584530953536064 : ℤ) :: (-970239691344126771835490464 : ℤ) :: (471849496728797453327677952 : ℤ) :: (-200228709971965847558266080 : ℤ) :: (74287447158763338654953928 : ℤ) :: (-24036083750312160987557944 : ℤ) :: (6773904445545718217303840 : ℤ) :: (-1648136006306391244361992 : ℤ) :: (348682264753216509527600 : ℤ) :: (-62769108022916042992968 : ℤ) :: (10443515887600292065824 : ℤ) :: (-1402761000709760431608 : ℤ) :: (247437294417096069096 : ℤ) :: (-19797528580074000000 : ℤ) :: (6671521483326000000 : ℤ) :: (0 : ℤ) :: (174201750000000000 : ℤ) :: ([] : List ℤ) := by decide

theorem pev_3_1 (z : ℝ) :
    B557.pev (B557.pget B557.P_g3 3 1) z = (174201750000000000 : ℝ) + (6671521483326000000 : ℝ) * z ^ 2 + (-19797528580074000000 : ℝ) * z ^ 3 + (247437294417096069096 : ℝ) * z ^ 4 + (-1402761000709760431608 : ℝ) * z ^ 5 + (10443515887600292065824 : ℝ) * z ^ 6 + (-62769108022916042992968 : ℝ) * z ^ 7 + (348682264753216509527600 : ℝ) * z ^ 8 + (-1648136006306391244361992 : ℝ) * z ^ 9 + (6773904445545718217303840 : ℝ) * z ^ 10 + (-24036083750312160987557944 : ℝ) * z ^ 11 + (74287447158763338654953928 : ℝ) * z ^ 12 + (-200228709971965847558266080 : ℝ) * z ^ 13 + (471849496728797453327677952 : ℝ) * z ^ 14 + (-970239691344126771835490464 : ℝ) * z ^ 15 + (1731691312717584530953536064 : ℝ) * z ^ 16 + (-2648274890815417717783241504 : ℝ) * z ^ 17 + (3377022759269984929358955904 : ℝ) * z ^ 18 + (-3360446151901210148680536800 : ℝ) * z ^ 19 + (2057659314314475269763470928 : ℝ) * z ^ 20 + (653739958976932356603243632 : ℝ) * z ^ 21 + (-4151680289253921297597916224 : ℝ) * z ^ 22 + (7156105570314713375171635728 : ℝ) * z ^ 23 + (-8345598553754790948443289824 : ℝ) * z ^ 24 + (7156105570314713375171635728 : ℝ) * z ^ 25 + (-4151680289253921297597916224 : ℝ) * z ^ 26 + (653739958976932356603243632 : ℝ) * z ^ 27 + (2057659314314475269763470928 : ℝ) * z ^ 28 + (-3360446151901210148680536800 : ℝ) * z ^ 29 + (3377022759269984929358955904 : ℝ) * z ^ 30 + (-2648274890815417717783241504 : ℝ) * z ^ 31 + (1731691312717584530953536064 : ℝ) * z ^ 32 + (-970239691344126771835490464 : ℝ) * z ^ 33 + (471849496728797453327677952 : ℝ) * z ^ 34 + (-200228709971965847558266080 : ℝ) * z ^ 35 + (74287447158763338654953928 : ℝ) * z ^ 36 + (-24036083750312160987557944 : ℝ) * z ^ 37 + (6773904445545718217303840 : ℝ) * z ^ 38 + (-1648136006306391244361992 : ℝ) * z ^ 39 + (348682264753216509527600 : ℝ) * z ^ 40 + (-62769108022916042992968 : ℝ) * z ^ 41 + (10443515887600292065824 : ℝ) * z ^ 42 + (-1402761000709760431608 : ℝ) * z ^ 43 + (247437294417096069096 : ℝ) * z ^ 44 + (-19797528580074000000 : ℝ) * z ^ 45 + (6671521483326000000 : ℝ) * z ^ 46 + (174201750000000000 : ℝ) * z ^ 48 := by
  rw [pget_3_1]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_18_13 (z : ℝ) :
    Q_of z (Fin.castAdd 24 18) (Fin.castAdd 24 13) =
      ((174201750000000000 : ℝ) + (6671521483326000000 : ℝ) * z ^ 2 + (-19797528580074000000 : ℝ) * z ^ 3 + (247437294417096069096 : ℝ) * z ^ 4 + (-1402761000709760431608 : ℝ) * z ^ 5 + (10443515887600292065824 : ℝ) * z ^ 6 + (-62769108022916042992968 : ℝ) * z ^ 7 + (348682264753216509527600 : ℝ) * z ^ 8 + (-1648136006306391244361992 : ℝ) * z ^ 9 + (6773904445545718217303840 : ℝ) * z ^ 10 + (-24036083750312160987557944 : ℝ) * z ^ 11 + (74287447158763338654953928 : ℝ) * z ^ 12 + (-200228709971965847558266080 : ℝ) * z ^ 13 + (471849496728797453327677952 : ℝ) * z ^ 14 + (-970239691344126771835490464 : ℝ) * z ^ 15 + (1731691312717584530953536064 : ℝ) * z ^ 16 + (-2648274890815417717783241504 : ℝ) * z ^ 17 + (3377022759269984929358955904 : ℝ) * z ^ 18 + (-3360446151901210148680536800 : ℝ) * z ^ 19 + (2057659314314475269763470928 : ℝ) * z ^ 20 + (653739958976932356603243632 : ℝ) * z ^ 21 + (-4151680289253921297597916224 : ℝ) * z ^ 22 + (7156105570314713375171635728 : ℝ) * z ^ 23 + (-8345598553754790948443289824 : ℝ) * z ^ 24 + (7156105570314713375171635728 : ℝ) * z ^ 25 + (-4151680289253921297597916224 : ℝ) * z ^ 26 + (653739958976932356603243632 : ℝ) * z ^ 27 + (2057659314314475269763470928 : ℝ) * z ^ 28 + (-3360446151901210148680536800 : ℝ) * z ^ 29 + (3377022759269984929358955904 : ℝ) * z ^ 30 + (-2648274890815417717783241504 : ℝ) * z ^ 31 + (1731691312717584530953536064 : ℝ) * z ^ 32 + (-970239691344126771835490464 : ℝ) * z ^ 33 + (471849496728797453327677952 : ℝ) * z ^ 34 + (-200228709971965847558266080 : ℝ) * z ^ 35 + (74287447158763338654953928 : ℝ) * z ^ 36 + (-24036083750312160987557944 : ℝ) * z ^ 37 + (6773904445545718217303840 : ℝ) * z ^ 38 + (-1648136006306391244361992 : ℝ) * z ^ 39 + (348682264753216509527600 : ℝ) * z ^ 40 + (-62769108022916042992968 : ℝ) * z ^ 41 + (10443515887600292065824 : ℝ) * z ^ 42 + (-1402761000709760431608 : ℝ) * z ^ 43 + (247437294417096069096 : ℝ) * z ^ 44 + (-19797528580074000000 : ℝ) * z ^ 45 + (6671521483326000000 : ℝ) * z ^ 46 + (174201750000000000 : ℝ) * z ^ 48) / 9677875000000000 := by
  have hj3 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
  rw [Q_collapse z (Fin.castAdd 24 18) (Fin.castAdd 24 13) row18_mem_idxL3 hj3,
      row18_idxOf_idxL3, hqj]
  change B557.pev (B557.pget B557.P_g3 3 1) z / 9677875000000000 = _
  rw [pev_3_1 z]

theorem entry_18_13 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    Q_of z (Fin.castAdd 24 18) (Fin.castAdd 24 13) =
      Pclear_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 13) := by
  have hj3 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
  have h5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by
    unfold idxL; decide
  have hA18 : A48_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 13) = a3Val z 3 1 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hA33 : A48_of z raw (Fin.natAdd 24 9) (Fin.castAdd 24 13) = a3Val z 5 1 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ h5.1 hj3, h5.2, hqj]
  have hB18 : B48_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 13) = b3Val z 3 1 := by
    rw [B48_of_eq_b3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.castAdd 24 18) (Fin.castAdd 24 13) = a3Val z 3 1 + a3Val z 5 1 := by
    rw [Lambda_mul_row18, hA18, hA33]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.castAdd 24 18) (Fin.castAdd 24 13) =
      a3Val z 3 0 * a3Val z 0 1 + a3Val z 3 1 * a3Val z 1 1 +
      a3Val z 3 2 * a3Val z 2 1 + a3Val z 3 3 * a3Val z 3 1 +
      a3Val z 3 4 * a3Val z 4 1 + a3Val z 3 5 * a3Val z 5 1 +
      a3Val z 3 6 * a3Val z 6 1 + a3Val z 3 7 * a3Val z 7 1 := by
    have hm0 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
    have hm1 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
    have hm2 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
    have hm3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := ⟨row18_mem_idxL3, row18_idxOf_idxL3⟩
    have hm4 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
    have hm5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
    have hm6 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
    have hm7 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
    rw [A48_of_mul_row18 z raw hraw3 (A48_of z raw) (Fin.castAdd 24 13),
        A48_of_eq_a3Val z raw hraw3 _ _ hm0.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm1.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm2.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm3.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm4.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm5.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm6.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm7.1 hj3,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2]
  rw [Q_of_18_13 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN_rr, CPhysUnit557ModeBlockCompression275.mode_square_rr, CPhysUnit557DenseRows14Polynomial279.gg_18,
    Lambda_row_18, rhoL_term4_rr, rhoL_term5_rr,
    hA18, hB18, hLA, A48_Lambda_row18_13 z raw hraw3, hAA,
    Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a3Val_3_0, a3Val_3_1, a3Val_3_2, a3Val_3_3, a3Val_3_4, a3Val_3_5, a3Val_3_6, a3Val_3_7, a3Val_0_1, a3Val_1_1, a3Val_2_1, a3Val_4_1, a3Val_5_1, a3Val_6_1, a3Val_7_1, b3Val_3_1, αL, δL]
  ring

theorem pget_3_2 : B557.pget B557.P_g3 3 2 = (174201750000000000 : ℤ) :: (0 : ℤ) :: (6671521483326000000 : ℤ) :: (-19797528580074000000 : ℤ) :: (247437294417096069096 : ℤ) :: (-1402761000709760431608 : ℤ) :: (10443515887600292065824 : ℤ) :: (-62769108022916042992968 : ℤ) :: (348682264753216509527600 : ℤ) :: (-1648136006306391244361992 : ℤ) :: (6773904445545718217303840 : ℤ) :: (-24036083750312160987557944 : ℤ) :: (74287447158763338654953928 : ℤ) :: (-200228709971965847558266080 : ℤ) :: (471849496728797453327677952 : ℤ) :: (-970239691344126771835490464 : ℤ) :: (1731691312717584530953536064 : ℤ) :: (-2648274890815417717783241504 : ℤ) :: (3377022759269984929358955904 : ℤ) :: (-3360446151901210148680536800 : ℤ) :: (2057659314314475269763470928 : ℤ) :: (653739958976932356603243632 : ℤ) :: (-4151680289253921297597916224 : ℤ) :: (7156105570314713375171635728 : ℤ) :: (-8345598553754790948443289824 : ℤ) :: (7156105570314713375171635728 : ℤ) :: (-4151680289253921297597916224 : ℤ) :: (653739958976932356603243632 : ℤ) :: (2057659314314475269763470928 : ℤ) :: (-3360446151901210148680536800 : ℤ) :: (3377022759269984929358955904 : ℤ) :: (-2648274890815417717783241504 : ℤ) :: (1731691312717584530953536064 : ℤ) :: (-970239691344126771835490464 : ℤ) :: (471849496728797453327677952 : ℤ) :: (-200228709971965847558266080 : ℤ) :: (74287447158763338654953928 : ℤ) :: (-24036083750312160987557944 : ℤ) :: (6773904445545718217303840 : ℤ) :: (-1648136006306391244361992 : ℤ) :: (348682264753216509527600 : ℤ) :: (-62769108022916042992968 : ℤ) :: (10443515887600292065824 : ℤ) :: (-1402761000709760431608 : ℤ) :: (247437294417096069096 : ℤ) :: (-19797528580074000000 : ℤ) :: (6671521483326000000 : ℤ) :: (0 : ℤ) :: (174201750000000000 : ℤ) :: ([] : List ℤ) := by decide

theorem pev_3_2 (z : ℝ) :
    B557.pev (B557.pget B557.P_g3 3 2) z = (174201750000000000 : ℝ) + (6671521483326000000 : ℝ) * z ^ 2 + (-19797528580074000000 : ℝ) * z ^ 3 + (247437294417096069096 : ℝ) * z ^ 4 + (-1402761000709760431608 : ℝ) * z ^ 5 + (10443515887600292065824 : ℝ) * z ^ 6 + (-62769108022916042992968 : ℝ) * z ^ 7 + (348682264753216509527600 : ℝ) * z ^ 8 + (-1648136006306391244361992 : ℝ) * z ^ 9 + (6773904445545718217303840 : ℝ) * z ^ 10 + (-24036083750312160987557944 : ℝ) * z ^ 11 + (74287447158763338654953928 : ℝ) * z ^ 12 + (-200228709971965847558266080 : ℝ) * z ^ 13 + (471849496728797453327677952 : ℝ) * z ^ 14 + (-970239691344126771835490464 : ℝ) * z ^ 15 + (1731691312717584530953536064 : ℝ) * z ^ 16 + (-2648274890815417717783241504 : ℝ) * z ^ 17 + (3377022759269984929358955904 : ℝ) * z ^ 18 + (-3360446151901210148680536800 : ℝ) * z ^ 19 + (2057659314314475269763470928 : ℝ) * z ^ 20 + (653739958976932356603243632 : ℝ) * z ^ 21 + (-4151680289253921297597916224 : ℝ) * z ^ 22 + (7156105570314713375171635728 : ℝ) * z ^ 23 + (-8345598553754790948443289824 : ℝ) * z ^ 24 + (7156105570314713375171635728 : ℝ) * z ^ 25 + (-4151680289253921297597916224 : ℝ) * z ^ 26 + (653739958976932356603243632 : ℝ) * z ^ 27 + (2057659314314475269763470928 : ℝ) * z ^ 28 + (-3360446151901210148680536800 : ℝ) * z ^ 29 + (3377022759269984929358955904 : ℝ) * z ^ 30 + (-2648274890815417717783241504 : ℝ) * z ^ 31 + (1731691312717584530953536064 : ℝ) * z ^ 32 + (-970239691344126771835490464 : ℝ) * z ^ 33 + (471849496728797453327677952 : ℝ) * z ^ 34 + (-200228709971965847558266080 : ℝ) * z ^ 35 + (74287447158763338654953928 : ℝ) * z ^ 36 + (-24036083750312160987557944 : ℝ) * z ^ 37 + (6773904445545718217303840 : ℝ) * z ^ 38 + (-1648136006306391244361992 : ℝ) * z ^ 39 + (348682264753216509527600 : ℝ) * z ^ 40 + (-62769108022916042992968 : ℝ) * z ^ 41 + (10443515887600292065824 : ℝ) * z ^ 42 + (-1402761000709760431608 : ℝ) * z ^ 43 + (247437294417096069096 : ℝ) * z ^ 44 + (-19797528580074000000 : ℝ) * z ^ 45 + (6671521483326000000 : ℝ) * z ^ 46 + (174201750000000000 : ℝ) * z ^ 48 := by
  rw [pget_3_2]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_18_17 (z : ℝ) :
    Q_of z (Fin.castAdd 24 18) (Fin.castAdd 24 17) =
      ((174201750000000000 : ℝ) + (6671521483326000000 : ℝ) * z ^ 2 + (-19797528580074000000 : ℝ) * z ^ 3 + (247437294417096069096 : ℝ) * z ^ 4 + (-1402761000709760431608 : ℝ) * z ^ 5 + (10443515887600292065824 : ℝ) * z ^ 6 + (-62769108022916042992968 : ℝ) * z ^ 7 + (348682264753216509527600 : ℝ) * z ^ 8 + (-1648136006306391244361992 : ℝ) * z ^ 9 + (6773904445545718217303840 : ℝ) * z ^ 10 + (-24036083750312160987557944 : ℝ) * z ^ 11 + (74287447158763338654953928 : ℝ) * z ^ 12 + (-200228709971965847558266080 : ℝ) * z ^ 13 + (471849496728797453327677952 : ℝ) * z ^ 14 + (-970239691344126771835490464 : ℝ) * z ^ 15 + (1731691312717584530953536064 : ℝ) * z ^ 16 + (-2648274890815417717783241504 : ℝ) * z ^ 17 + (3377022759269984929358955904 : ℝ) * z ^ 18 + (-3360446151901210148680536800 : ℝ) * z ^ 19 + (2057659314314475269763470928 : ℝ) * z ^ 20 + (653739958976932356603243632 : ℝ) * z ^ 21 + (-4151680289253921297597916224 : ℝ) * z ^ 22 + (7156105570314713375171635728 : ℝ) * z ^ 23 + (-8345598553754790948443289824 : ℝ) * z ^ 24 + (7156105570314713375171635728 : ℝ) * z ^ 25 + (-4151680289253921297597916224 : ℝ) * z ^ 26 + (653739958976932356603243632 : ℝ) * z ^ 27 + (2057659314314475269763470928 : ℝ) * z ^ 28 + (-3360446151901210148680536800 : ℝ) * z ^ 29 + (3377022759269984929358955904 : ℝ) * z ^ 30 + (-2648274890815417717783241504 : ℝ) * z ^ 31 + (1731691312717584530953536064 : ℝ) * z ^ 32 + (-970239691344126771835490464 : ℝ) * z ^ 33 + (471849496728797453327677952 : ℝ) * z ^ 34 + (-200228709971965847558266080 : ℝ) * z ^ 35 + (74287447158763338654953928 : ℝ) * z ^ 36 + (-24036083750312160987557944 : ℝ) * z ^ 37 + (6773904445545718217303840 : ℝ) * z ^ 38 + (-1648136006306391244361992 : ℝ) * z ^ 39 + (348682264753216509527600 : ℝ) * z ^ 40 + (-62769108022916042992968 : ℝ) * z ^ 41 + (10443515887600292065824 : ℝ) * z ^ 42 + (-1402761000709760431608 : ℝ) * z ^ 43 + (247437294417096069096 : ℝ) * z ^ 44 + (-19797528580074000000 : ℝ) * z ^ 45 + (6671521483326000000 : ℝ) * z ^ 46 + (174201750000000000 : ℝ) * z ^ 48) / 9677875000000000 := by
  have hj3 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
  rw [Q_collapse z (Fin.castAdd 24 18) (Fin.castAdd 24 17) row18_mem_idxL3 hj3,
      row18_idxOf_idxL3, hqj]
  change B557.pev (B557.pget B557.P_g3 3 2) z / 9677875000000000 = _
  rw [pev_3_2 z]

theorem entry_18_17 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    Q_of z (Fin.castAdd 24 18) (Fin.castAdd 24 17) =
      Pclear_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 17) := by
  have hj3 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
  have h5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by
    unfold idxL; decide
  have hA18 : A48_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 17) = a3Val z 3 2 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hA33 : A48_of z raw (Fin.natAdd 24 9) (Fin.castAdd 24 17) = a3Val z 5 2 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ h5.1 hj3, h5.2, hqj]
  have hB18 : B48_of z raw (Fin.castAdd 24 18) (Fin.castAdd 24 17) = b3Val z 3 2 := by
    rw [B48_of_eq_b3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.castAdd 24 18) (Fin.castAdd 24 17) = a3Val z 3 2 + a3Val z 5 2 := by
    rw [Lambda_mul_row18, hA18, hA33]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.castAdd 24 18) (Fin.castAdd 24 17) =
      a3Val z 3 0 * a3Val z 0 2 + a3Val z 3 1 * a3Val z 1 2 +
      a3Val z 3 2 * a3Val z 2 2 + a3Val z 3 3 * a3Val z 3 2 +
      a3Val z 3 4 * a3Val z 4 2 + a3Val z 3 5 * a3Val z 5 2 +
      a3Val z 3 6 * a3Val z 6 2 + a3Val z 3 7 * a3Val z 7 2 := by
    have hm0 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
    have hm1 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
    have hm2 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
    have hm3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := ⟨row18_mem_idxL3, row18_idxOf_idxL3⟩
    have hm4 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
    have hm5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
    have hm6 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
    have hm7 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
    rw [A48_of_mul_row18 z raw hraw3 (A48_of z raw) (Fin.castAdd 24 17),
        A48_of_eq_a3Val z raw hraw3 _ _ hm0.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm1.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm2.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm3.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm4.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm5.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm6.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm7.1 hj3,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2]
  rw [Q_of_18_17 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN_rr, CPhysUnit557ModeBlockCompression275.mode_square_rr, CPhysUnit557DenseRows14Polynomial279.gg_18,
    Lambda_row_18, rhoL_term4_rr, rhoL_term5_rr,
    hA18, hB18, hLA, A48_Lambda_row18_17 z raw hraw3, hAA,
    Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a3Val_3_0, a3Val_3_1, a3Val_3_2, a3Val_3_3, a3Val_3_4, a3Val_3_5, a3Val_3_6, a3Val_3_7, a3Val_0_2, a3Val_1_2, a3Val_2_2, a3Val_4_2, a3Val_5_2, a3Val_6_2, a3Val_7_2, b3Val_3_2, αL, δL]
  ring

theorem pget_3_4 : B557.pget B557.P_g3 3 4 = (0 : ℤ) :: (0 : ℤ) :: (-288345704670000000 : ℤ) :: (2369304065610000000 : ℤ) :: (-18969970319093256324 : ℤ) :: (135349351258015513008 : ℤ) :: (-901803834523562481136 : ℤ) :: (5813307258463686291216 : ℤ) :: (-29974029680523132644152 : ℤ) :: (126918638186180762321808 : ℤ) :: (-427308919408830517455472 : ℤ) :: (1150126594523122601845040 : ℤ) :: (-2341725058863832568262708 : ℤ) :: (3037383523265247051174720 : ℤ) :: (411252546538165994088384 : ℤ) :: (-15908778441175802242871744 : ℤ) :: (54114710470079451148106592 : ℤ) :: (-120930469278418831382988480 : ℤ) :: (202680967513013569520822080 : ℤ) :: (-256239175637078130215834432 : ℤ) :: (218168980498971439720699064 : ℤ) :: (-46607381495166228010512736 : ℤ) :: (-228910528366735403355577120 : ℤ) :: (492790434329685284525061600 : ℤ) :: (-602353196639106901400078416 : ℤ) :: (492790434329685284525061600 : ℤ) :: (-228910528366735403355577120 : ℤ) :: (-46607381495166228010512736 : ℤ) :: (218168980498971439720699064 : ℤ) :: (-256239175637078130215834432 : ℤ) :: (202680967513013569520822080 : ℤ) :: (-120930469278418831382988480 : ℤ) :: (54114710470079451148106592 : ℤ) :: (-15908778441175802242871744 : ℤ) :: (411252546538165994088384 : ℤ) :: (3037383523265247051174720 : ℤ) :: (-2341725058863832568262708 : ℤ) :: (1150126594523122601845040 : ℤ) :: (-427308919408830517455472 : ℤ) :: (126918638186180762321808 : ℤ) :: (-29974029680523132644152 : ℤ) :: (5813307258463686291216 : ℤ) :: (-901803834523562481136 : ℤ) :: (135349351258015513008 : ℤ) :: (-18969970319093256324 : ℤ) :: (2369304065610000000 : ℤ) :: (-288345704670000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: ([] : List ℤ) := by decide

theorem pev_3_4 (z : ℝ) :
    B557.pev (B557.pget B557.P_g3 3 4) z = (-288345704670000000 : ℝ) * z ^ 2 + (2369304065610000000 : ℝ) * z ^ 3 + (-18969970319093256324 : ℝ) * z ^ 4 + (135349351258015513008 : ℝ) * z ^ 5 + (-901803834523562481136 : ℝ) * z ^ 6 + (5813307258463686291216 : ℝ) * z ^ 7 + (-29974029680523132644152 : ℝ) * z ^ 8 + (126918638186180762321808 : ℝ) * z ^ 9 + (-427308919408830517455472 : ℝ) * z ^ 10 + (1150126594523122601845040 : ℝ) * z ^ 11 + (-2341725058863832568262708 : ℝ) * z ^ 12 + (3037383523265247051174720 : ℝ) * z ^ 13 + (411252546538165994088384 : ℝ) * z ^ 14 + (-15908778441175802242871744 : ℝ) * z ^ 15 + (54114710470079451148106592 : ℝ) * z ^ 16 + (-120930469278418831382988480 : ℝ) * z ^ 17 + (202680967513013569520822080 : ℝ) * z ^ 18 + (-256239175637078130215834432 : ℝ) * z ^ 19 + (218168980498971439720699064 : ℝ) * z ^ 20 + (-46607381495166228010512736 : ℝ) * z ^ 21 + (-228910528366735403355577120 : ℝ) * z ^ 22 + (492790434329685284525061600 : ℝ) * z ^ 23 + (-602353196639106901400078416 : ℝ) * z ^ 24 + (492790434329685284525061600 : ℝ) * z ^ 25 + (-228910528366735403355577120 : ℝ) * z ^ 26 + (-46607381495166228010512736 : ℝ) * z ^ 27 + (218168980498971439720699064 : ℝ) * z ^ 28 + (-256239175637078130215834432 : ℝ) * z ^ 29 + (202680967513013569520822080 : ℝ) * z ^ 30 + (-120930469278418831382988480 : ℝ) * z ^ 31 + (54114710470079451148106592 : ℝ) * z ^ 32 + (-15908778441175802242871744 : ℝ) * z ^ 33 + (411252546538165994088384 : ℝ) * z ^ 34 + (3037383523265247051174720 : ℝ) * z ^ 35 + (-2341725058863832568262708 : ℝ) * z ^ 36 + (1150126594523122601845040 : ℝ) * z ^ 37 + (-427308919408830517455472 : ℝ) * z ^ 38 + (126918638186180762321808 : ℝ) * z ^ 39 + (-29974029680523132644152 : ℝ) * z ^ 40 + (5813307258463686291216 : ℝ) * z ^ 41 + (-901803834523562481136 : ℝ) * z ^ 42 + (135349351258015513008 : ℝ) * z ^ 43 + (-18969970319093256324 : ℝ) * z ^ 44 + (2369304065610000000 : ℝ) * z ^ 45 + (-288345704670000000 : ℝ) * z ^ 46 := by
  rw [pget_3_4]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_18_24 (z : ℝ) :
    Q_of z (Fin.castAdd 24 18) (Fin.natAdd 24 0) =
      ((-288345704670000000 : ℝ) * z ^ 2 + (2369304065610000000 : ℝ) * z ^ 3 + (-18969970319093256324 : ℝ) * z ^ 4 + (135349351258015513008 : ℝ) * z ^ 5 + (-901803834523562481136 : ℝ) * z ^ 6 + (5813307258463686291216 : ℝ) * z ^ 7 + (-29974029680523132644152 : ℝ) * z ^ 8 + (126918638186180762321808 : ℝ) * z ^ 9 + (-427308919408830517455472 : ℝ) * z ^ 10 + (1150126594523122601845040 : ℝ) * z ^ 11 + (-2341725058863832568262708 : ℝ) * z ^ 12 + (3037383523265247051174720 : ℝ) * z ^ 13 + (411252546538165994088384 : ℝ) * z ^ 14 + (-15908778441175802242871744 : ℝ) * z ^ 15 + (54114710470079451148106592 : ℝ) * z ^ 16 + (-120930469278418831382988480 : ℝ) * z ^ 17 + (202680967513013569520822080 : ℝ) * z ^ 18 + (-256239175637078130215834432 : ℝ) * z ^ 19 + (218168980498971439720699064 : ℝ) * z ^ 20 + (-46607381495166228010512736 : ℝ) * z ^ 21 + (-228910528366735403355577120 : ℝ) * z ^ 22 + (492790434329685284525061600 : ℝ) * z ^ 23 + (-602353196639106901400078416 : ℝ) * z ^ 24 + (492790434329685284525061600 : ℝ) * z ^ 25 + (-228910528366735403355577120 : ℝ) * z ^ 26 + (-46607381495166228010512736 : ℝ) * z ^ 27 + (218168980498971439720699064 : ℝ) * z ^ 28 + (-256239175637078130215834432 : ℝ) * z ^ 29 + (202680967513013569520822080 : ℝ) * z ^ 30 + (-120930469278418831382988480 : ℝ) * z ^ 31 + (54114710470079451148106592 : ℝ) * z ^ 32 + (-15908778441175802242871744 : ℝ) * z ^ 33 + (411252546538165994088384 : ℝ) * z ^ 34 + (3037383523265247051174720 : ℝ) * z ^ 35 + (-2341725058863832568262708 : ℝ) * z ^ 36 + (1150126594523122601845040 : ℝ) * z ^ 37 + (-427308919408830517455472 : ℝ) * z ^ 38 + (126918638186180762321808 : ℝ) * z ^ 39 + (-29974029680523132644152 : ℝ) * z ^ 40 + (5813307258463686291216 : ℝ) * z ^ 41 + (-901803834523562481136 : ℝ) * z ^ 42 + (135349351258015513008 : ℝ) * z ^ 43 + (-18969970319093256324 : ℝ) * z ^ 44 + (2369304065610000000 : ℝ) * z ^ 45 + (-288345704670000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj3 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
  rw [Q_collapse z (Fin.castAdd 24 18) (Fin.natAdd 24 0) row18_mem_idxL3 hj3,
      row18_idxOf_idxL3, hqj]
  change B557.pev (B557.pget B557.P_g3 3 4) z / 9677875000000000 = _
  rw [pev_3_4 z]

theorem entry_18_24 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    Q_of z (Fin.castAdd 24 18) (Fin.natAdd 24 0) =
      Pclear_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 0) := by
  have hj3 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
  have h5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by
    unfold idxL; decide
  have hA18 : A48_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 0) = a3Val z 3 4 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hA33 : A48_of z raw (Fin.natAdd 24 9) (Fin.natAdd 24 0) = a3Val z 5 4 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ h5.1 hj3, h5.2, hqj]
  have hB18 : B48_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 0) = b3Val z 3 4 := by
    rw [B48_of_eq_b3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.castAdd 24 18) (Fin.natAdd 24 0) = a3Val z 3 4 + a3Val z 5 4 := by
    rw [Lambda_mul_row18, hA18, hA33]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.castAdd 24 18) (Fin.natAdd 24 0) =
      a3Val z 3 0 * a3Val z 0 4 + a3Val z 3 1 * a3Val z 1 4 +
      a3Val z 3 2 * a3Val z 2 4 + a3Val z 3 3 * a3Val z 3 4 +
      a3Val z 3 4 * a3Val z 4 4 + a3Val z 3 5 * a3Val z 5 4 +
      a3Val z 3 6 * a3Val z 6 4 + a3Val z 3 7 * a3Val z 7 4 := by
    have hm0 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
    have hm1 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
    have hm2 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
    have hm3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := ⟨row18_mem_idxL3, row18_idxOf_idxL3⟩
    have hm4 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
    have hm5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
    have hm6 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
    have hm7 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
    rw [A48_of_mul_row18 z raw hraw3 (A48_of z raw) (Fin.natAdd 24 0),
        A48_of_eq_a3Val z raw hraw3 _ _ hm0.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm1.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm2.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm3.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm4.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm5.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm6.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm7.1 hj3,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2]
  rw [Q_of_18_24 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN_ri, CPhysUnit557ModeBlockCompression275.mode_square_ri, CPhysUnit557Rows18_19Clearing272.G_row_18,
    Lambda_row_18, rhoL_term4_ri, rhoL_term5_ri,
    hA18, hB18, hLA, A48_Lambda_row18_24 z raw hraw3, hAA,
    Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a3Val_3_0, a3Val_3_1, a3Val_3_2, a3Val_3_3, a3Val_3_4, a3Val_3_5, a3Val_3_6, a3Val_3_7, a3Val_0_4, a3Val_1_4, a3Val_2_4, a3Val_4_4, a3Val_5_4, a3Val_6_4, a3Val_7_4, b3Val_3_4, αL, δL]
  ring

theorem pget_3_5 : B557.pget B557.P_g3 3 5 = (0 : ℤ) :: (0 : ℤ) :: (3376959689475000000 : ℤ) :: (-38385088038612000000 : ℤ) :: (375605257252180116693 : ℤ) :: (-2711880283020155755776 : ℤ) :: (19727431203019444743896 : ℤ) :: (-123762791567617705951104 : ℤ) :: (691969318436410734740334 : ℤ) :: (-3300551828590849682752896 : ℤ) :: (13619853417471297281760088 : ℤ) :: (-48499914292805474902695680 : ℤ) :: (150444108116446351157347313 : ℤ) :: (-407133277556466912889305856 : ℤ) :: (964249788787018622736428128 : ℤ) :: (-1993908865231322714794372096 : ℤ) :: (3582723957376008588404224552 : ℤ) :: (-5521247440310846384159883264 : ℤ) :: (7110558947025781400795667744 : ℤ) :: (-7180944021733352478946533376 : ℤ) :: (4575504358827538563157779514 : ℤ) :: (1014443590048868308001829888 : ℤ) :: (-8311983615028090173781891696 : ℤ) :: (14628334263852206319591420160 : ℤ) :: (-17134932180702435462179833132 : ℤ) :: (14628334263852206319591420160 : ℤ) :: (-8311983615028090173781891696 : ℤ) :: (1014443590048868308001829888 : ℤ) :: (4575504358827538563157779514 : ℤ) :: (-7180944021733352478946533376 : ℤ) :: (7110558947025781400795667744 : ℤ) :: (-5521247440310846384159883264 : ℤ) :: (3582723957376008588404224552 : ℤ) :: (-1993908865231322714794372096 : ℤ) :: (964249788787018622736428128 : ℤ) :: (-407133277556466912889305856 : ℤ) :: (150444108116446351157347313 : ℤ) :: (-48499914292805474902695680 : ℤ) :: (13619853417471297281760088 : ℤ) :: (-3300551828590849682752896 : ℤ) :: (691969318436410734740334 : ℤ) :: (-123762791567617705951104 : ℤ) :: (19727431203019444743896 : ℤ) :: (-2711880283020155755776 : ℤ) :: (375605257252180116693 : ℤ) :: (-38385088038612000000 : ℤ) :: (3376959689475000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: ([] : List ℤ) := by decide

theorem pev_3_5 (z : ℝ) :
    B557.pev (B557.pget B557.P_g3 3 5) z = (3376959689475000000 : ℝ) * z ^ 2 + (-38385088038612000000 : ℝ) * z ^ 3 + (375605257252180116693 : ℝ) * z ^ 4 + (-2711880283020155755776 : ℝ) * z ^ 5 + (19727431203019444743896 : ℝ) * z ^ 6 + (-123762791567617705951104 : ℝ) * z ^ 7 + (691969318436410734740334 : ℝ) * z ^ 8 + (-3300551828590849682752896 : ℝ) * z ^ 9 + (13619853417471297281760088 : ℝ) * z ^ 10 + (-48499914292805474902695680 : ℝ) * z ^ 11 + (150444108116446351157347313 : ℝ) * z ^ 12 + (-407133277556466912889305856 : ℝ) * z ^ 13 + (964249788787018622736428128 : ℝ) * z ^ 14 + (-1993908865231322714794372096 : ℝ) * z ^ 15 + (3582723957376008588404224552 : ℝ) * z ^ 16 + (-5521247440310846384159883264 : ℝ) * z ^ 17 + (7110558947025781400795667744 : ℝ) * z ^ 18 + (-7180944021733352478946533376 : ℝ) * z ^ 19 + (4575504358827538563157779514 : ℝ) * z ^ 20 + (1014443590048868308001829888 : ℝ) * z ^ 21 + (-8311983615028090173781891696 : ℝ) * z ^ 22 + (14628334263852206319591420160 : ℝ) * z ^ 23 + (-17134932180702435462179833132 : ℝ) * z ^ 24 + (14628334263852206319591420160 : ℝ) * z ^ 25 + (-8311983615028090173781891696 : ℝ) * z ^ 26 + (1014443590048868308001829888 : ℝ) * z ^ 27 + (4575504358827538563157779514 : ℝ) * z ^ 28 + (-7180944021733352478946533376 : ℝ) * z ^ 29 + (7110558947025781400795667744 : ℝ) * z ^ 30 + (-5521247440310846384159883264 : ℝ) * z ^ 31 + (3582723957376008588404224552 : ℝ) * z ^ 32 + (-1993908865231322714794372096 : ℝ) * z ^ 33 + (964249788787018622736428128 : ℝ) * z ^ 34 + (-407133277556466912889305856 : ℝ) * z ^ 35 + (150444108116446351157347313 : ℝ) * z ^ 36 + (-48499914292805474902695680 : ℝ) * z ^ 37 + (13619853417471297281760088 : ℝ) * z ^ 38 + (-3300551828590849682752896 : ℝ) * z ^ 39 + (691969318436410734740334 : ℝ) * z ^ 40 + (-123762791567617705951104 : ℝ) * z ^ 41 + (19727431203019444743896 : ℝ) * z ^ 42 + (-2711880283020155755776 : ℝ) * z ^ 43 + (375605257252180116693 : ℝ) * z ^ 44 + (-38385088038612000000 : ℝ) * z ^ 45 + (3376959689475000000 : ℝ) * z ^ 46 := by
  rw [pget_3_5]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_18_33 (z : ℝ) :
    Q_of z (Fin.castAdd 24 18) (Fin.natAdd 24 9) =
      ((3376959689475000000 : ℝ) * z ^ 2 + (-38385088038612000000 : ℝ) * z ^ 3 + (375605257252180116693 : ℝ) * z ^ 4 + (-2711880283020155755776 : ℝ) * z ^ 5 + (19727431203019444743896 : ℝ) * z ^ 6 + (-123762791567617705951104 : ℝ) * z ^ 7 + (691969318436410734740334 : ℝ) * z ^ 8 + (-3300551828590849682752896 : ℝ) * z ^ 9 + (13619853417471297281760088 : ℝ) * z ^ 10 + (-48499914292805474902695680 : ℝ) * z ^ 11 + (150444108116446351157347313 : ℝ) * z ^ 12 + (-407133277556466912889305856 : ℝ) * z ^ 13 + (964249788787018622736428128 : ℝ) * z ^ 14 + (-1993908865231322714794372096 : ℝ) * z ^ 15 + (3582723957376008588404224552 : ℝ) * z ^ 16 + (-5521247440310846384159883264 : ℝ) * z ^ 17 + (7110558947025781400795667744 : ℝ) * z ^ 18 + (-7180944021733352478946533376 : ℝ) * z ^ 19 + (4575504358827538563157779514 : ℝ) * z ^ 20 + (1014443590048868308001829888 : ℝ) * z ^ 21 + (-8311983615028090173781891696 : ℝ) * z ^ 22 + (14628334263852206319591420160 : ℝ) * z ^ 23 + (-17134932180702435462179833132 : ℝ) * z ^ 24 + (14628334263852206319591420160 : ℝ) * z ^ 25 + (-8311983615028090173781891696 : ℝ) * z ^ 26 + (1014443590048868308001829888 : ℝ) * z ^ 27 + (4575504358827538563157779514 : ℝ) * z ^ 28 + (-7180944021733352478946533376 : ℝ) * z ^ 29 + (7110558947025781400795667744 : ℝ) * z ^ 30 + (-5521247440310846384159883264 : ℝ) * z ^ 31 + (3582723957376008588404224552 : ℝ) * z ^ 32 + (-1993908865231322714794372096 : ℝ) * z ^ 33 + (964249788787018622736428128 : ℝ) * z ^ 34 + (-407133277556466912889305856 : ℝ) * z ^ 35 + (150444108116446351157347313 : ℝ) * z ^ 36 + (-48499914292805474902695680 : ℝ) * z ^ 37 + (13619853417471297281760088 : ℝ) * z ^ 38 + (-3300551828590849682752896 : ℝ) * z ^ 39 + (691969318436410734740334 : ℝ) * z ^ 40 + (-123762791567617705951104 : ℝ) * z ^ 41 + (19727431203019444743896 : ℝ) * z ^ 42 + (-2711880283020155755776 : ℝ) * z ^ 43 + (375605257252180116693 : ℝ) * z ^ 44 + (-38385088038612000000 : ℝ) * z ^ 45 + (3376959689475000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj3 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
  rw [Q_collapse z (Fin.castAdd 24 18) (Fin.natAdd 24 9) row18_mem_idxL3 hj3,
      row18_idxOf_idxL3, hqj]
  change B557.pev (B557.pget B557.P_g3 3 5) z / 9677875000000000 = _
  rw [pev_3_5 z]

theorem entry_18_33 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    Q_of z (Fin.castAdd 24 18) (Fin.natAdd 24 9) =
      Pclear_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 9) := by
  have hj3 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
  have h5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by
    unfold idxL; decide
  have hA18 : A48_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 9) = a3Val z 3 5 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hA33 : A48_of z raw (Fin.natAdd 24 9) (Fin.natAdd 24 9) = a3Val z 5 5 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ h5.1 hj3, h5.2]
  have hB18 : B48_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 9) = b3Val z 3 5 := by
    rw [B48_of_eq_b3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.castAdd 24 18) (Fin.natAdd 24 9) = a3Val z 3 5 + a3Val z 5 5 := by
    rw [Lambda_mul_row18, hA18, hA33]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.castAdd 24 18) (Fin.natAdd 24 9) =
      a3Val z 3 0 * a3Val z 0 5 + a3Val z 3 1 * a3Val z 1 5 +
      a3Val z 3 2 * a3Val z 2 5 + a3Val z 3 3 * a3Val z 3 5 +
      a3Val z 3 4 * a3Val z 4 5 + a3Val z 3 5 * a3Val z 5 5 +
      a3Val z 3 6 * a3Val z 6 5 + a3Val z 3 7 * a3Val z 7 5 := by
    have hm0 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
    have hm1 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
    have hm2 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
    have hm3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := ⟨row18_mem_idxL3, row18_idxOf_idxL3⟩
    have hm4 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
    have hm5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
    have hm6 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
    have hm7 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
    rw [A48_of_mul_row18 z raw hraw3 (A48_of z raw) (Fin.natAdd 24 9),
        A48_of_eq_a3Val z raw hraw3 _ _ hm0.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm1.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm2.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm3.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm4.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm5.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm6.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm7.1 hj3,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2]
  rw [Q_of_18_33 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN_ri, CPhysUnit557ModeBlockCompression275.mode_square_ri, CPhysUnit557Rows18_19Clearing272.G_row_18,
    Lambda_row_18, rhoL_term4_ri, rhoL_term5_ri,
    hA18, hB18, hLA, A48_Lambda_row18_33 z raw hraw3, hAA,
    Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a3Val_3_0, a3Val_3_1, a3Val_3_2, a3Val_3_3, a3Val_3_4, a3Val_3_5, a3Val_3_6, a3Val_3_7, a3Val_0_5, a3Val_1_5, a3Val_2_5, a3Val_4_5, a3Val_5_5, a3Val_6_5, a3Val_7_5, b3Val_3_5, αL, δL]
  ring

theorem pget_3_6 : B557.pget B557.P_g3 3 6 = (0 : ℤ) :: (0 : ℤ) :: (-1097065483326000000 : ℤ) :: (19797528580074000000 : ℤ) :: (-177059787417096069096 : ℤ) :: (1402761000709760431608 : ℤ) :: (-9936240391600292065824 : ℤ) :: (62769108022916042992968 : ℤ) :: (-346273751357716509527600 : ℤ) :: (1648136006306391244361992 : ℤ) :: (-6765838207713718217303840 : ℤ) :: (24036083750312160987557944 : ℤ) :: (-74267813227924338654953928 : ℤ) :: (200228709971965847558266080 : ℤ) :: (-471814862633669453327677952 : ℤ) :: (970239691344126771835490464 : ℤ) :: (-1731649618748134280953536064 : ℤ) :: (2648274890815417717783241504 : ℤ) :: (-3376997551579952929358955904 : ℤ) :: (3360446151901210148680536800 : ℤ) :: (-2057677769944677269763470928 : ℤ) :: (-653739958976932356603243632 : ℤ) :: (4151611868380977297597916224 : ℤ) :: (-7156105570314713375171635728 : ℤ) :: (8345507851084407948443289824 : ℤ) :: (-7156105570314713375171635728 : ℤ) :: (4151611868380977297597916224 : ℤ) :: (-653739958976932356603243632 : ℤ) :: (-2057677769944677269763470928 : ℤ) :: (3360446151901210148680536800 : ℤ) :: (-3376997551579952929358955904 : ℤ) :: (2648274890815417717783241504 : ℤ) :: (-1731649618748134280953536064 : ℤ) :: (970239691344126771835490464 : ℤ) :: (-471814862633669453327677952 : ℤ) :: (200228709971965847558266080 : ℤ) :: (-74267813227924338654953928 : ℤ) :: (24036083750312160987557944 : ℤ) :: (-6765838207713718217303840 : ℤ) :: (1648136006306391244361992 : ℤ) :: (-346273751357716509527600 : ℤ) :: (62769108022916042992968 : ℤ) :: (-9936240391600292065824 : ℤ) :: (1402761000709760431608 : ℤ) :: (-177059787417096069096 : ℤ) :: (19797528580074000000 : ℤ) :: (-1097065483326000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: ([] : List ℤ) := by decide

theorem pev_3_6 (z : ℝ) :
    B557.pev (B557.pget B557.P_g3 3 6) z = (-1097065483326000000 : ℝ) * z ^ 2 + (19797528580074000000 : ℝ) * z ^ 3 + (-177059787417096069096 : ℝ) * z ^ 4 + (1402761000709760431608 : ℝ) * z ^ 5 + (-9936240391600292065824 : ℝ) * z ^ 6 + (62769108022916042992968 : ℝ) * z ^ 7 + (-346273751357716509527600 : ℝ) * z ^ 8 + (1648136006306391244361992 : ℝ) * z ^ 9 + (-6765838207713718217303840 : ℝ) * z ^ 10 + (24036083750312160987557944 : ℝ) * z ^ 11 + (-74267813227924338654953928 : ℝ) * z ^ 12 + (200228709971965847558266080 : ℝ) * z ^ 13 + (-471814862633669453327677952 : ℝ) * z ^ 14 + (970239691344126771835490464 : ℝ) * z ^ 15 + (-1731649618748134280953536064 : ℝ) * z ^ 16 + (2648274890815417717783241504 : ℝ) * z ^ 17 + (-3376997551579952929358955904 : ℝ) * z ^ 18 + (3360446151901210148680536800 : ℝ) * z ^ 19 + (-2057677769944677269763470928 : ℝ) * z ^ 20 + (-653739958976932356603243632 : ℝ) * z ^ 21 + (4151611868380977297597916224 : ℝ) * z ^ 22 + (-7156105570314713375171635728 : ℝ) * z ^ 23 + (8345507851084407948443289824 : ℝ) * z ^ 24 + (-7156105570314713375171635728 : ℝ) * z ^ 25 + (4151611868380977297597916224 : ℝ) * z ^ 26 + (-653739958976932356603243632 : ℝ) * z ^ 27 + (-2057677769944677269763470928 : ℝ) * z ^ 28 + (3360446151901210148680536800 : ℝ) * z ^ 29 + (-3376997551579952929358955904 : ℝ) * z ^ 30 + (2648274890815417717783241504 : ℝ) * z ^ 31 + (-1731649618748134280953536064 : ℝ) * z ^ 32 + (970239691344126771835490464 : ℝ) * z ^ 33 + (-471814862633669453327677952 : ℝ) * z ^ 34 + (200228709971965847558266080 : ℝ) * z ^ 35 + (-74267813227924338654953928 : ℝ) * z ^ 36 + (24036083750312160987557944 : ℝ) * z ^ 37 + (-6765838207713718217303840 : ℝ) * z ^ 38 + (1648136006306391244361992 : ℝ) * z ^ 39 + (-346273751357716509527600 : ℝ) * z ^ 40 + (62769108022916042992968 : ℝ) * z ^ 41 + (-9936240391600292065824 : ℝ) * z ^ 42 + (1402761000709760431608 : ℝ) * z ^ 43 + (-177059787417096069096 : ℝ) * z ^ 44 + (19797528580074000000 : ℝ) * z ^ 45 + (-1097065483326000000 : ℝ) * z ^ 46 := by
  rw [pget_3_6]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_18_38 (z : ℝ) :
    Q_of z (Fin.castAdd 24 18) (Fin.natAdd 24 14) =
      ((-1097065483326000000 : ℝ) * z ^ 2 + (19797528580074000000 : ℝ) * z ^ 3 + (-177059787417096069096 : ℝ) * z ^ 4 + (1402761000709760431608 : ℝ) * z ^ 5 + (-9936240391600292065824 : ℝ) * z ^ 6 + (62769108022916042992968 : ℝ) * z ^ 7 + (-346273751357716509527600 : ℝ) * z ^ 8 + (1648136006306391244361992 : ℝ) * z ^ 9 + (-6765838207713718217303840 : ℝ) * z ^ 10 + (24036083750312160987557944 : ℝ) * z ^ 11 + (-74267813227924338654953928 : ℝ) * z ^ 12 + (200228709971965847558266080 : ℝ) * z ^ 13 + (-471814862633669453327677952 : ℝ) * z ^ 14 + (970239691344126771835490464 : ℝ) * z ^ 15 + (-1731649618748134280953536064 : ℝ) * z ^ 16 + (2648274890815417717783241504 : ℝ) * z ^ 17 + (-3376997551579952929358955904 : ℝ) * z ^ 18 + (3360446151901210148680536800 : ℝ) * z ^ 19 + (-2057677769944677269763470928 : ℝ) * z ^ 20 + (-653739958976932356603243632 : ℝ) * z ^ 21 + (4151611868380977297597916224 : ℝ) * z ^ 22 + (-7156105570314713375171635728 : ℝ) * z ^ 23 + (8345507851084407948443289824 : ℝ) * z ^ 24 + (-7156105570314713375171635728 : ℝ) * z ^ 25 + (4151611868380977297597916224 : ℝ) * z ^ 26 + (-653739958976932356603243632 : ℝ) * z ^ 27 + (-2057677769944677269763470928 : ℝ) * z ^ 28 + (3360446151901210148680536800 : ℝ) * z ^ 29 + (-3376997551579952929358955904 : ℝ) * z ^ 30 + (2648274890815417717783241504 : ℝ) * z ^ 31 + (-1731649618748134280953536064 : ℝ) * z ^ 32 + (970239691344126771835490464 : ℝ) * z ^ 33 + (-471814862633669453327677952 : ℝ) * z ^ 34 + (200228709971965847558266080 : ℝ) * z ^ 35 + (-74267813227924338654953928 : ℝ) * z ^ 36 + (24036083750312160987557944 : ℝ) * z ^ 37 + (-6765838207713718217303840 : ℝ) * z ^ 38 + (1648136006306391244361992 : ℝ) * z ^ 39 + (-346273751357716509527600 : ℝ) * z ^ 40 + (62769108022916042992968 : ℝ) * z ^ 41 + (-9936240391600292065824 : ℝ) * z ^ 42 + (1402761000709760431608 : ℝ) * z ^ 43 + (-177059787417096069096 : ℝ) * z ^ 44 + (19797528580074000000 : ℝ) * z ^ 45 + (-1097065483326000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj3 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
  rw [Q_collapse z (Fin.castAdd 24 18) (Fin.natAdd 24 14) row18_mem_idxL3 hj3,
      row18_idxOf_idxL3, hqj]
  change B557.pev (B557.pget B557.P_g3 3 6) z / 9677875000000000 = _
  rw [pev_3_6 z]

theorem entry_18_38 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    Q_of z (Fin.castAdd 24 18) (Fin.natAdd 24 14) =
      Pclear_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 14) := by
  have hj3 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
  have h5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by
    unfold idxL; decide
  have hA18 : A48_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 14) = a3Val z 3 6 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hA33 : A48_of z raw (Fin.natAdd 24 9) (Fin.natAdd 24 14) = a3Val z 5 6 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ h5.1 hj3, h5.2, hqj]
  have hB18 : B48_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 14) = b3Val z 3 6 := by
    rw [B48_of_eq_b3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.castAdd 24 18) (Fin.natAdd 24 14) = a3Val z 3 6 + a3Val z 5 6 := by
    rw [Lambda_mul_row18, hA18, hA33]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.castAdd 24 18) (Fin.natAdd 24 14) =
      a3Val z 3 0 * a3Val z 0 6 + a3Val z 3 1 * a3Val z 1 6 +
      a3Val z 3 2 * a3Val z 2 6 + a3Val z 3 3 * a3Val z 3 6 +
      a3Val z 3 4 * a3Val z 4 6 + a3Val z 3 5 * a3Val z 5 6 +
      a3Val z 3 6 * a3Val z 6 6 + a3Val z 3 7 * a3Val z 7 6 := by
    have hm0 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
    have hm1 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
    have hm2 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
    have hm3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := ⟨row18_mem_idxL3, row18_idxOf_idxL3⟩
    have hm4 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
    have hm5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
    have hm6 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
    have hm7 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
    rw [A48_of_mul_row18 z raw hraw3 (A48_of z raw) (Fin.natAdd 24 14),
        A48_of_eq_a3Val z raw hraw3 _ _ hm0.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm1.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm2.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm3.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm4.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm5.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm6.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm7.1 hj3,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2]
  rw [Q_of_18_38 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN_ri, CPhysUnit557ModeBlockCompression275.mode_square_ri, CPhysUnit557Rows18_19Clearing272.G_row_18,
    Lambda_row_18, rhoL_term4_ri, rhoL_term5_ri,
    hA18, hB18, hLA, A48_Lambda_row18_38 z raw hraw3, hAA,
    Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a3Val_3_0, a3Val_3_1, a3Val_3_2, a3Val_3_3, a3Val_3_4, a3Val_3_5, a3Val_3_6, a3Val_3_7, a3Val_0_6, a3Val_1_6, a3Val_2_6, a3Val_4_6, a3Val_5_6, a3Val_6_6, a3Val_7_6, b3Val_3_6, αL, δL]
  ring

theorem pget_3_7 : B557.pget B557.P_g3 3 7 = (0 : ℤ) :: (0 : ℤ) :: (1097065483326000000 : ℤ) :: (-19797528580074000000 : ℤ) :: (177059787417096069096 : ℤ) :: (-1402761000709760431608 : ℤ) :: (9936240391600292065824 : ℤ) :: (-62769108022916042992968 : ℤ) :: (346273751357716509527600 : ℤ) :: (-1648136006306391244361992 : ℤ) :: (6765838207713718217303840 : ℤ) :: (-24036083750312160987557944 : ℤ) :: (74267813227924338654953928 : ℤ) :: (-200228709971965847558266080 : ℤ) :: (471814862633669453327677952 : ℤ) :: (-970239691344126771835490464 : ℤ) :: (1731649618748134280953536064 : ℤ) :: (-2648274890815417717783241504 : ℤ) :: (3376997551579952929358955904 : ℤ) :: (-3360446151901210148680536800 : ℤ) :: (2057677769944677269763470928 : ℤ) :: (653739958976932356603243632 : ℤ) :: (-4151611868380977297597916224 : ℤ) :: (7156105570314713375171635728 : ℤ) :: (-8345507851084407948443289824 : ℤ) :: (7156105570314713375171635728 : ℤ) :: (-4151611868380977297597916224 : ℤ) :: (653739958976932356603243632 : ℤ) :: (2057677769944677269763470928 : ℤ) :: (-3360446151901210148680536800 : ℤ) :: (3376997551579952929358955904 : ℤ) :: (-2648274890815417717783241504 : ℤ) :: (1731649618748134280953536064 : ℤ) :: (-970239691344126771835490464 : ℤ) :: (471814862633669453327677952 : ℤ) :: (-200228709971965847558266080 : ℤ) :: (74267813227924338654953928 : ℤ) :: (-24036083750312160987557944 : ℤ) :: (6765838207713718217303840 : ℤ) :: (-1648136006306391244361992 : ℤ) :: (346273751357716509527600 : ℤ) :: (-62769108022916042992968 : ℤ) :: (9936240391600292065824 : ℤ) :: (-1402761000709760431608 : ℤ) :: (177059787417096069096 : ℤ) :: (-19797528580074000000 : ℤ) :: (1097065483326000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: ([] : List ℤ) := by decide

theorem pev_3_7 (z : ℝ) :
    B557.pev (B557.pget B557.P_g3 3 7) z = (1097065483326000000 : ℝ) * z ^ 2 + (-19797528580074000000 : ℝ) * z ^ 3 + (177059787417096069096 : ℝ) * z ^ 4 + (-1402761000709760431608 : ℝ) * z ^ 5 + (9936240391600292065824 : ℝ) * z ^ 6 + (-62769108022916042992968 : ℝ) * z ^ 7 + (346273751357716509527600 : ℝ) * z ^ 8 + (-1648136006306391244361992 : ℝ) * z ^ 9 + (6765838207713718217303840 : ℝ) * z ^ 10 + (-24036083750312160987557944 : ℝ) * z ^ 11 + (74267813227924338654953928 : ℝ) * z ^ 12 + (-200228709971965847558266080 : ℝ) * z ^ 13 + (471814862633669453327677952 : ℝ) * z ^ 14 + (-970239691344126771835490464 : ℝ) * z ^ 15 + (1731649618748134280953536064 : ℝ) * z ^ 16 + (-2648274890815417717783241504 : ℝ) * z ^ 17 + (3376997551579952929358955904 : ℝ) * z ^ 18 + (-3360446151901210148680536800 : ℝ) * z ^ 19 + (2057677769944677269763470928 : ℝ) * z ^ 20 + (653739958976932356603243632 : ℝ) * z ^ 21 + (-4151611868380977297597916224 : ℝ) * z ^ 22 + (7156105570314713375171635728 : ℝ) * z ^ 23 + (-8345507851084407948443289824 : ℝ) * z ^ 24 + (7156105570314713375171635728 : ℝ) * z ^ 25 + (-4151611868380977297597916224 : ℝ) * z ^ 26 + (653739958976932356603243632 : ℝ) * z ^ 27 + (2057677769944677269763470928 : ℝ) * z ^ 28 + (-3360446151901210148680536800 : ℝ) * z ^ 29 + (3376997551579952929358955904 : ℝ) * z ^ 30 + (-2648274890815417717783241504 : ℝ) * z ^ 31 + (1731649618748134280953536064 : ℝ) * z ^ 32 + (-970239691344126771835490464 : ℝ) * z ^ 33 + (471814862633669453327677952 : ℝ) * z ^ 34 + (-200228709971965847558266080 : ℝ) * z ^ 35 + (74267813227924338654953928 : ℝ) * z ^ 36 + (-24036083750312160987557944 : ℝ) * z ^ 37 + (6765838207713718217303840 : ℝ) * z ^ 38 + (-1648136006306391244361992 : ℝ) * z ^ 39 + (346273751357716509527600 : ℝ) * z ^ 40 + (-62769108022916042992968 : ℝ) * z ^ 41 + (9936240391600292065824 : ℝ) * z ^ 42 + (-1402761000709760431608 : ℝ) * z ^ 43 + (177059787417096069096 : ℝ) * z ^ 44 + (-19797528580074000000 : ℝ) * z ^ 45 + (1097065483326000000 : ℝ) * z ^ 46 := by
  rw [pget_3_7]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_18_40 (z : ℝ) :
    Q_of z (Fin.castAdd 24 18) (Fin.natAdd 24 16) =
      ((1097065483326000000 : ℝ) * z ^ 2 + (-19797528580074000000 : ℝ) * z ^ 3 + (177059787417096069096 : ℝ) * z ^ 4 + (-1402761000709760431608 : ℝ) * z ^ 5 + (9936240391600292065824 : ℝ) * z ^ 6 + (-62769108022916042992968 : ℝ) * z ^ 7 + (346273751357716509527600 : ℝ) * z ^ 8 + (-1648136006306391244361992 : ℝ) * z ^ 9 + (6765838207713718217303840 : ℝ) * z ^ 10 + (-24036083750312160987557944 : ℝ) * z ^ 11 + (74267813227924338654953928 : ℝ) * z ^ 12 + (-200228709971965847558266080 : ℝ) * z ^ 13 + (471814862633669453327677952 : ℝ) * z ^ 14 + (-970239691344126771835490464 : ℝ) * z ^ 15 + (1731649618748134280953536064 : ℝ) * z ^ 16 + (-2648274890815417717783241504 : ℝ) * z ^ 17 + (3376997551579952929358955904 : ℝ) * z ^ 18 + (-3360446151901210148680536800 : ℝ) * z ^ 19 + (2057677769944677269763470928 : ℝ) * z ^ 20 + (653739958976932356603243632 : ℝ) * z ^ 21 + (-4151611868380977297597916224 : ℝ) * z ^ 22 + (7156105570314713375171635728 : ℝ) * z ^ 23 + (-8345507851084407948443289824 : ℝ) * z ^ 24 + (7156105570314713375171635728 : ℝ) * z ^ 25 + (-4151611868380977297597916224 : ℝ) * z ^ 26 + (653739958976932356603243632 : ℝ) * z ^ 27 + (2057677769944677269763470928 : ℝ) * z ^ 28 + (-3360446151901210148680536800 : ℝ) * z ^ 29 + (3376997551579952929358955904 : ℝ) * z ^ 30 + (-2648274890815417717783241504 : ℝ) * z ^ 31 + (1731649618748134280953536064 : ℝ) * z ^ 32 + (-970239691344126771835490464 : ℝ) * z ^ 33 + (471814862633669453327677952 : ℝ) * z ^ 34 + (-200228709971965847558266080 : ℝ) * z ^ 35 + (74267813227924338654953928 : ℝ) * z ^ 36 + (-24036083750312160987557944 : ℝ) * z ^ 37 + (6765838207713718217303840 : ℝ) * z ^ 38 + (-1648136006306391244361992 : ℝ) * z ^ 39 + (346273751357716509527600 : ℝ) * z ^ 40 + (-62769108022916042992968 : ℝ) * z ^ 41 + (9936240391600292065824 : ℝ) * z ^ 42 + (-1402761000709760431608 : ℝ) * z ^ 43 + (177059787417096069096 : ℝ) * z ^ 44 + (-19797528580074000000 : ℝ) * z ^ 45 + (1097065483326000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj3 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
  rw [Q_collapse z (Fin.castAdd 24 18) (Fin.natAdd 24 16) row18_mem_idxL3 hj3,
      row18_idxOf_idxL3, hqj]
  change B557.pev (B557.pget B557.P_g3 3 7) z / 9677875000000000 = _
  rw [pev_3_7 z]

theorem entry_18_40 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw3 : raw 3 = raw3L) :
    Q_of z (Fin.castAdd 24 18) (Fin.natAdd 24 16) =
      Pclear_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 16) := by
  have hj3 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 := by unfold idxL; decide
  have hqj : (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
  have h5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by
    unfold idxL; decide
  have hA18 : A48_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 16) = a3Val z 3 7 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hA33 : A48_of z raw (Fin.natAdd 24 9) (Fin.natAdd 24 16) = a3Val z 5 7 := by
    rw [A48_of_eq_a3Val z raw hraw3 _ _ h5.1 hj3, h5.2, hqj]
  have hB18 : B48_of z raw (Fin.castAdd 24 18) (Fin.natAdd 24 16) = b3Val z 3 7 := by
    rw [B48_of_eq_b3Val z raw hraw3 _ _ row18_mem_idxL3 hj3, row18_idxOf_idxL3, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.castAdd 24 18) (Fin.natAdd 24 16) = a3Val z 3 7 + a3Val z 5 7 := by
    rw [Lambda_mul_row18, hA18, hA33]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.castAdd 24 18) (Fin.natAdd 24 16) =
      a3Val z 3 0 * a3Val z 0 7 + a3Val z 3 1 * a3Val z 1 7 +
      a3Val z 3 2 * a3Val z 2 7 + a3Val z 3 3 * a3Val z 3 7 +
      a3Val z 3 4 * a3Val z 4 7 + a3Val z 3 5 * a3Val z 5 7 +
      a3Val z 3 6 * a3Val z 6 7 + a3Val z 3 7 * a3Val z 7 7 := by
    have hm0 : (Fin.castAdd 24 (3 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (3 : Fin 24)).val = 0 := by unfold idxL; decide
    have hm1 : (Fin.castAdd 24 (13 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (13 : Fin 24)).val = 1 := by unfold idxL; decide
    have hm2 : (Fin.castAdd 24 (17 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (17 : Fin 24)).val = 2 := by unfold idxL; decide
    have hm3 : (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.castAdd 24 (18 : Fin 24)).val = 3 := ⟨row18_mem_idxL3, row18_idxOf_idxL3⟩
    have hm4 : (Fin.natAdd 24 (0 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (0 : Fin 24)).val = 4 := by unfold idxL; decide
    have hm5 : (Fin.natAdd 24 (9 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (9 : Fin 24)).val = 5 := by unfold idxL; decide
    have hm6 : (Fin.natAdd 24 (14 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (14 : Fin 24)).val = 6 := by unfold idxL; decide
    have hm7 : (Fin.natAdd 24 (16 : Fin 24)).val ∈ idxL 3 ∧ (idxL 3).idxOf (Fin.natAdd 24 (16 : Fin 24)).val = 7 := by unfold idxL; decide
    rw [A48_of_mul_row18 z raw hraw3 (A48_of z raw) (Fin.natAdd 24 16),
        A48_of_eq_a3Val z raw hraw3 _ _ hm0.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm1.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm2.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm3.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm4.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm5.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm6.1 hj3,
        A48_of_eq_a3Val z raw hraw3 _ _ hm7.1 hj3,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2]
  rw [Q_of_18_40 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN_ri, CPhysUnit557ModeBlockCompression275.mode_square_ri, CPhysUnit557Rows18_19Clearing272.G_row_18,
    Lambda_row_18, rhoL_term4_ri, rhoL_term5_ri,
    hA18, hB18, hLA, A48_Lambda_row18_40 z raw hraw3, hAA,
    Matrix.one_apply]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a3Val_3_0, a3Val_3_1, a3Val_3_2, a3Val_3_3, a3Val_3_4, a3Val_3_5, a3Val_3_6, a3Val_3_7, a3Val_0_7, a3Val_1_7, a3Val_2_7, a3Val_4_7, a3Val_5_7, a3Val_6_7, a3Val_7_7, b3Val_3_7, αL, δL]
  ring

theorem col_cases_of_row18 (j : Fin (24 + 24)) (hj : j.val ≠ 18)
    (hg : ∃ g : Fin 8, (Fin.castAdd 24 (18 : Fin 24)).val ∈ idxL g ∧ j.val ∈ idxL g) :
    j = Fin.castAdd 24 3 ∨ j = Fin.castAdd 24 13 ∨ j = Fin.castAdd 24 17 ∨
    j = Fin.natAdd 24 0 ∨ j = Fin.natAdd 24 9 ∨ j = Fin.natAdd 24 14 ∨
    j = Fin.natAdd 24 16 := by
  revert j
  unfold idxL
  decide

theorem literal_unit557_dense_row18_off_diagonal
    (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 18) (hj : j.val ≠ 18) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let raw : Fin 8 → List (List (List ℚ)) := ![[
      [
        [(-25061/1000000), (27071/250000), (-22527/200000), (22527/200000), (25061/1000000), (-22527/200000), (-22527/200000), (27071/250000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000), (-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000)],
        [(25061/1000000), (-27071/250000), (22527/200000), (-22527/200000), (-25061/1000000), (22527/200000), (22527/200000), (-27071/250000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)]
      ],
      [
        [(59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500), (-59509/1000000), (4213/62500), (4213/62500), (-214281/1000000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-4213/62500), (48017/200000), (-26939/200000), (26939/200000), (4213/62500), (-26939/200000), (-26939/200000), (48017/200000)],
        [(-59509/1000000), (214281/1000000), (-4213/62500), (4213/62500), (59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)]
      ],
      [
        [(26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000), (-26619/1000000), (5047/500000), (5047/500000), (-33713/1000000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000), (5047/500000), (246317/1000000), (246317/1000000), (-58747/125000)],
        [(-26619/1000000), (33713/1000000), (-5047/500000), (5047/500000), (26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)]
      ],
      [
        [(12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000), (-12507/1000000), (44533/1000000), (44533/1000000), (-59857/1000000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000), (44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000)],
        [(-12507/1000000), (59857/1000000), (-44533/1000000), (44533/1000000), (12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)]
      ],
      [
        [(-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000), (1167/250000), (-16459/1000000), (-16459/1000000), (72843/1000000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000), (-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000)],
        [(1167/250000), (-72843/1000000), (16459/1000000), (-16459/1000000), (-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)]
      ],
      [
        [(-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000), (3943/1000000), (5393/1000000), (5393/1000000), (2577/100000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000), (5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000)],
        [(3943/1000000), (-2577/100000), (-5393/1000000), (5393/1000000), (-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)]
      ],
      [
        [(-98/15625), (48439/1000000), (-863/125000), (863/125000), (98/15625), (-863/125000), (-863/125000), (48439/1000000)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(863/125000), (-932/15625), (45601/1000000), (-45601/1000000), (-863/125000), (45601/1000000), (45601/1000000), (-932/15625)],
        [(98/15625), (-48439/1000000), (863/125000), (-863/125000), (-98/15625), (863/125000), (863/125000), (-48439/1000000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)]
      ],
      [
        [(-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000), (1241/250000), (1451/1000000), (1451/1000000), (30411/1000000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000), (1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000)],
        [(1241/250000), (-30411/1000000), (-1451/1000000), (1451/1000000), (-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)]
      ]
    ],
    [
      [
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000), (8809/500000), (-8809/500000), (-20653/500000), (-5487/62500), (-20653/500000)],
        [(4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000), (4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (-8809/500000), (20653/500000), (-5487/62500), (-20653/500000), (-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (-7391/1000000), (-21171/1000000), (-1803/40000), (-21171/1000000)],
        [(3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (-7391/1000000), (21171/1000000), (-1803/40000), (-21171/1000000), (-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (3223/1000000), (9099/1000000), (19337/1000000), (9099/1000000)],
        [(-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000), (541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (3223/1000000), (-9099/1000000), (19337/1000000), (9099/1000000), (3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000), (19/20000), (-19/20000), (-2707/1000000), (-359/62500), (-2707/1000000)],
        [(7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000), (7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625), (-79/500000), (79/500000), (7/15625), (19/20000), (7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (-19/20000), (2707/1000000), (-359/62500), (-2707/1000000), (-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000), (-1/4000), (1/4000), (361/500000), (1529/1000000), (361/500000)],
        [(-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000), (-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000), (41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (1/4000), (-361/500000), (1529/1000000), (361/500000), (1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000), (63/1000000), (-63/1000000), (-37/200000), (-39/100000), (-37/200000)],
        [(3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000), (3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000), (-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (-63/1000000), (37/200000), (-39/100000), (-37/200000), (-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000), (-1/62500), (1/62500), (23/500000), (49/500000), (23/500000)],
        [(-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000), (-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000), (3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (1/62500), (-23/500000), (49/500000), (23/500000), (1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(1/250000), (1/250000), (-3/250000), (3/125000), (3/250000), (1/250000), (-1/250000), (-3/250000), (-3/125000), (-3/250000)],
        [(1/500000), (1/500000), (-3/500000), (3/250000), (3/500000), (1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000), (-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(-1/250000), (-1/250000), (3/250000), (-3/125000), (-3/250000), (-1/250000), (1/250000), (3/250000), (3/125000), (3/250000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000), (541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000), (303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625), (-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000), (-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000), (41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000), (59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000), (-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000), (-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000), (3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000), (7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000), (-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000), (-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000), (-27071/250000), (-134731/500000), (25911/1000000), (-25911/1000000)],
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(27071/250000), (25911/1000000), (25911/1000000), (-134731/500000), (27071/250000), (134731/500000), (-25911/1000000), (25911/1000000)],
        [(-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000), (-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)]
      ],
      [
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000), (214281/1000000), (-486087/1000000), (48017/200000), (-48017/200000)],
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-214281/1000000), (48017/200000), (48017/200000), (-486087/1000000), (-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000)],
        [(4213/62500), (-26939/200000), (-26939/200000), (48017/200000), (4213/62500), (-48017/200000), (26939/200000), (-26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)]
      ],
      [
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(33713/1000000), (58747/125000), (58747/125000), (-431311/500000), (33713/1000000), (431311/500000), (-58747/125000), (58747/125000)],
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-33713/1000000), (-58747/125000), (-58747/125000), (431311/500000), (-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000)],
        [(5047/500000), (246317/1000000), (246317/1000000), (-58747/125000), (5047/500000), (58747/125000), (-246317/1000000), (246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)]
      ],
      [
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000), (59857/1000000), (-792249/1000000), (79573/200000), (-79573/200000)],
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-59857/1000000), (79573/200000), (79573/200000), (-792249/1000000), (-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000)],
        [(44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000), (44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)]
      ],
      [
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(-72843/1000000), (138297/500000), (138297/500000), (-112287/200000), (-72843/1000000), (112287/200000), (-138297/500000), (138297/500000)],
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(72843/1000000), (-138297/500000), (-138297/500000), (112287/200000), (72843/1000000), (-112287/200000), (138297/500000), (-138297/500000)],
        [(-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000), (-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)]
      ],
      [
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250), (-2577/100000), (-1419/6250), (97863/1000000), (-97863/1000000)],
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(2577/100000), (97863/1000000), (97863/1000000), (-1419/6250), (2577/100000), (1419/6250), (-97863/1000000), (97863/1000000)],
        [(5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000), (5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)]
      ],
      [
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(-48439/1000000), (932/15625), (932/15625), (-11751/100000), (-48439/1000000), (11751/100000), (-932/15625), (932/15625)],
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(48439/1000000), (-932/15625), (-932/15625), (11751/100000), (48439/1000000), (-11751/100000), (932/15625), (-932/15625)],
        [(-863/125000), (45601/1000000), (45601/1000000), (-932/15625), (-863/125000), (932/15625), (-45601/1000000), (45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)]
      ],
      [
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000), (-30411/1000000), (-18111/250000), (29149/500000), (-29149/500000)],
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(30411/1000000), (29149/500000), (29149/500000), (-18111/250000), (30411/1000000), (18111/250000), (-29149/500000), (29149/500000)],
        [(1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000), (1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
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
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 :=
      ![B557.P_g0, B557.P_g1, B557.P_g2, B557.P_g3,
        B557.P_g4, B557.P_g5, B557.P_g6, B557.P_g7];
    let den : Fin 8 → ℝ :=
      ![9677875000000000, 9677875000000000, 9677875000000000,
        9677875000000000, 557, 557, 557, 557];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b)
          ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z / den b
      else 0;
    (∃ g : Fin 8, i.val ∈ idx g ∧ j.val ∈ idx g) →
      Q i j = Pclear i j := by
  intro idx raw Cj α δ Λ Gc rho d b k e A48 B48 Pclear idx2 tab den Q hg
  have hraw3 : raw 3 = raw3L := rfl
  have hi_eq : i = Fin.castAdd 24 (18 : Fin 24) := Fin.ext (by rw [hi]; rfl)
  rw [hi_eq] at hg ⊢
  rcases col_cases_of_row18 j hj hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry_18_3 z raw hraw3
  · exact entry_18_13 z raw hraw3
  · exact entry_18_17 z raw hraw3
  · exact entry_18_24 z raw hraw3
  · exact entry_18_33 z raw hraw3
  · exact entry_18_38 z raw hraw3
  · exact entry_18_40 z raw hraw3
end CPhysUnit557DenseRow18OffDiagonal336
