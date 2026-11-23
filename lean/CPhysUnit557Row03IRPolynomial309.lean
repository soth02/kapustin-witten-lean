import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557ModeBlockCompression275
import Cert557
import Dense03Meridian
import Dense03TableValues
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557Row03IRPolynomial309

private noncomputable def idx : Fin 8 → List ℕ :=
  ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43],
    [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40],
    [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]

private noncomputable def raw0 : List (List (List ℚ)) :=
[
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
    ]

private noncomputable def CjWith (raw : Fin 8 → List (List (List ℚ))) :
    Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
  ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
    ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
      ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
  else 0

private noncomputable def α : ℝ := 556 / 557
private noncomputable def δ : ℝ := 1 / 557
private noncomputable def Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
private noncomputable def Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)
private noncomputable def rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
  Fin.addCases
    (fun r : Fin 24 => Fin.addCases
      (fun q : Fin 24 => (A r q).re)
      (fun q : Fin 24 => -(A r q).im) j)
    (fun r : Fin 24 => Fin.addCases
      (fun q : Fin 24 => (A r q).im)
      (fun q : Fin 24 => (A r q).re) j) i
private noncomputable def d (z : ℝ) : ℝ := 1 + z ^ 2
private noncomputable def b (z : ℝ) : ℝ := 1 - z ^ 2
private noncomputable def k (z : ℝ) : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4
private noncomputable def e (z : ℝ) : ℝ := 4 * z - d z
private noncomputable def A48With (raw : Fin 8 → List (List (List ℚ))) (z : ℝ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  ∑ l : Fin 8, (e z ^ l.val * d z ^ (7 - l.val)) • CjWith raw l
private noncomputable def B48With (raw : Fin 8 → List (List (List ℚ))) (z : ℝ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  ∑ l : Fin 8, (2 * (l.val : ℝ) * e z ^ (l.val - 1) * d z ^ (8 - l.val)) • CjWith raw l
private noncomputable def PcWith (raw : Fin 8 → List (List (List ℚ))) (z : ℝ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  (9 * d z ^ 20) • rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) (b z))) +
  (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) •
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Λ + 1) +
  ((α / 4 - δ) * k z ^ 2 * d z ^ 20) • 1 +
  (48 * z ^ 2 * k z * d z ^ 20) •
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
  (144 * z ^ 2 * b z ^ 2 * d z ^ 20) •
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) +
  (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) • A48With raw z +
  (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) • B48With raw z -
  (16 * z ^ 4 * k z ^ 2 * d z ^ 9) • (Λ * A48With raw z + A48With raw z * Λ) -
  (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) • (A48With raw z * A48With raw z)

private theorem idx27_eq : (27 : Fin (24 + 24)) = Fin.natAdd 24 (3 : Fin 24) := rfl
private theorem idx0_eq : (0 : Fin (24 + 24)) = Fin.castAdd 24 (0 : Fin 24) := rfl
private theorem idx9_eq : (9 : Fin (24 + 24)) = Fin.castAdd 24 (9 : Fin 24) := rfl
private theorem idx14_eq : (14 : Fin (24 + 24)) = Fin.castAdd 24 (14 : Fin 24) := rfl
private theorem idx16_eq : (16 : Fin (24 + 24)) = Fin.castAdd 24 (16 : Fin 24) := rfl
private theorem idx37_eq : (37 : Fin (24 + 24)) = Fin.natAdd 24 (13 : Fin 24) := rfl
private theorem idx41_eq : (41 : Fin (24 + 24)) = Fin.natAdd 24 (17 : Fin 24) := rfl
private theorem idx42_eq : (42 : Fin (24 + 24)) = Fin.natAdd 24 (18 : Fin 24) := rfl

private theorem sum_fin24 (g : Fin 24 → ℝ) :
    (∑ q : Fin 24, g q) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 +
      g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 +
      g 16 + g 17 + g 18 + g 19 + g 20 + g 21 + g 22 + g 23 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring_nf
  rfl

private theorem sum_fin48_of_support_g0 (f : Fin (24 + 24) → ℝ)
    (hf : ∀ c : Fin (24 + 24), c.val ∉ idx 0 → f c = 0) :
    (∑ c : Fin (24 + 24), f c) =
      f 0 + f 9 + f 14 + f 16 + f 27 + f 37 + f 41 + f 42 := by
  have hc0 : f (Fin.castAdd 24 (0 : Fin 24)) = f 0 := rfl
  have hc1 : f (Fin.castAdd 24 (1 : Fin 24)) = 0 := hf (Fin.castAdd 24 (1 : Fin 24)) (by decide)
  have hc2 : f (Fin.castAdd 24 (2 : Fin 24)) = 0 := hf (Fin.castAdd 24 (2 : Fin 24)) (by decide)
  have hc3 : f (Fin.castAdd 24 (3 : Fin 24)) = 0 := hf (Fin.castAdd 24 (3 : Fin 24)) (by decide)
  have hc4 : f (Fin.castAdd 24 (4 : Fin 24)) = 0 := hf (Fin.castAdd 24 (4 : Fin 24)) (by decide)
  have hc5 : f (Fin.castAdd 24 (5 : Fin 24)) = 0 := hf (Fin.castAdd 24 (5 : Fin 24)) (by decide)
  have hc6 : f (Fin.castAdd 24 (6 : Fin 24)) = 0 := hf (Fin.castAdd 24 (6 : Fin 24)) (by decide)
  have hc7 : f (Fin.castAdd 24 (7 : Fin 24)) = 0 := hf (Fin.castAdd 24 (7 : Fin 24)) (by decide)
  have hc8 : f (Fin.castAdd 24 (8 : Fin 24)) = 0 := hf (Fin.castAdd 24 (8 : Fin 24)) (by decide)
  have hc9 : f (Fin.castAdd 24 (9 : Fin 24)) = f 9 := rfl
  have hc10 : f (Fin.castAdd 24 (10 : Fin 24)) = 0 := hf (Fin.castAdd 24 (10 : Fin 24)) (by decide)
  have hc11 : f (Fin.castAdd 24 (11 : Fin 24)) = 0 := hf (Fin.castAdd 24 (11 : Fin 24)) (by decide)
  have hc12 : f (Fin.castAdd 24 (12 : Fin 24)) = 0 := hf (Fin.castAdd 24 (12 : Fin 24)) (by decide)
  have hc13 : f (Fin.castAdd 24 (13 : Fin 24)) = 0 := hf (Fin.castAdd 24 (13 : Fin 24)) (by decide)
  have hc14 : f (Fin.castAdd 24 (14 : Fin 24)) = f 14 := rfl
  have hc15 : f (Fin.castAdd 24 (15 : Fin 24)) = 0 := hf (Fin.castAdd 24 (15 : Fin 24)) (by decide)
  have hc16 : f (Fin.castAdd 24 (16 : Fin 24)) = f 16 := rfl
  have hc17 : f (Fin.castAdd 24 (17 : Fin 24)) = 0 := hf (Fin.castAdd 24 (17 : Fin 24)) (by decide)
  have hc18 : f (Fin.castAdd 24 (18 : Fin 24)) = 0 := hf (Fin.castAdd 24 (18 : Fin 24)) (by decide)
  have hc19 : f (Fin.castAdd 24 (19 : Fin 24)) = 0 := hf (Fin.castAdd 24 (19 : Fin 24)) (by decide)
  have hc20 : f (Fin.castAdd 24 (20 : Fin 24)) = 0 := hf (Fin.castAdd 24 (20 : Fin 24)) (by decide)
  have hc21 : f (Fin.castAdd 24 (21 : Fin 24)) = 0 := hf (Fin.castAdd 24 (21 : Fin 24)) (by decide)
  have hc22 : f (Fin.castAdd 24 (22 : Fin 24)) = 0 := hf (Fin.castAdd 24 (22 : Fin 24)) (by decide)
  have hc23 : f (Fin.castAdd 24 (23 : Fin 24)) = 0 := hf (Fin.castAdd 24 (23 : Fin 24)) (by decide)
  have hn0 : f (Fin.natAdd 24 (0 : Fin 24)) = 0 := hf (Fin.natAdd 24 (0 : Fin 24)) (by decide)
  have hn1 : f (Fin.natAdd 24 (1 : Fin 24)) = 0 := hf (Fin.natAdd 24 (1 : Fin 24)) (by decide)
  have hn2 : f (Fin.natAdd 24 (2 : Fin 24)) = 0 := hf (Fin.natAdd 24 (2 : Fin 24)) (by decide)
  have hn3 : f (Fin.natAdd 24 (3 : Fin 24)) = f 27 := rfl
  have hn4 : f (Fin.natAdd 24 (4 : Fin 24)) = 0 := hf (Fin.natAdd 24 (4 : Fin 24)) (by decide)
  have hn5 : f (Fin.natAdd 24 (5 : Fin 24)) = 0 := hf (Fin.natAdd 24 (5 : Fin 24)) (by decide)
  have hn6 : f (Fin.natAdd 24 (6 : Fin 24)) = 0 := hf (Fin.natAdd 24 (6 : Fin 24)) (by decide)
  have hn7 : f (Fin.natAdd 24 (7 : Fin 24)) = 0 := hf (Fin.natAdd 24 (7 : Fin 24)) (by decide)
  have hn8 : f (Fin.natAdd 24 (8 : Fin 24)) = 0 := hf (Fin.natAdd 24 (8 : Fin 24)) (by decide)
  have hn9 : f (Fin.natAdd 24 (9 : Fin 24)) = 0 := hf (Fin.natAdd 24 (9 : Fin 24)) (by decide)
  have hn10 : f (Fin.natAdd 24 (10 : Fin 24)) = 0 := hf (Fin.natAdd 24 (10 : Fin 24)) (by decide)
  have hn11 : f (Fin.natAdd 24 (11 : Fin 24)) = 0 := hf (Fin.natAdd 24 (11 : Fin 24)) (by decide)
  have hn12 : f (Fin.natAdd 24 (12 : Fin 24)) = 0 := hf (Fin.natAdd 24 (12 : Fin 24)) (by decide)
  have hn13 : f (Fin.natAdd 24 (13 : Fin 24)) = f 37 := rfl
  have hn14 : f (Fin.natAdd 24 (14 : Fin 24)) = 0 := hf (Fin.natAdd 24 (14 : Fin 24)) (by decide)
  have hn15 : f (Fin.natAdd 24 (15 : Fin 24)) = 0 := hf (Fin.natAdd 24 (15 : Fin 24)) (by decide)
  have hn16 : f (Fin.natAdd 24 (16 : Fin 24)) = 0 := hf (Fin.natAdd 24 (16 : Fin 24)) (by decide)
  have hn17 : f (Fin.natAdd 24 (17 : Fin 24)) = f 41 := rfl
  have hn18 : f (Fin.natAdd 24 (18 : Fin 24)) = f 42 := rfl
  have hn19 : f (Fin.natAdd 24 (19 : Fin 24)) = 0 := hf (Fin.natAdd 24 (19 : Fin 24)) (by decide)
  have hn20 : f (Fin.natAdd 24 (20 : Fin 24)) = 0 := hf (Fin.natAdd 24 (20 : Fin 24)) (by decide)
  have hn21 : f (Fin.natAdd 24 (21 : Fin 24)) = 0 := hf (Fin.natAdd 24 (21 : Fin 24)) (by decide)
  have hn22 : f (Fin.natAdd 24 (22 : Fin 24)) = 0 := hf (Fin.natAdd 24 (22 : Fin 24)) (by decide)
  have hn23 : f (Fin.natAdd 24 (23 : Fin 24)) = 0 := hf (Fin.natAdd 24 (23 : Fin 24)) (by decide)
  rw [Fin.sum_univ_add, sum_fin24, sum_fin24, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16, hn17, hn18, hn19, hn20, hn21, hn22, hn23]
  ring

private theorem cj_row27_zero (raw : Fin 8 → List (List (List ℚ)))
    (l : Fin 8) (c : Fin (24 + 24)) (hc : c.val ∉ idx 0) :
    CjWith raw l 27 c = 0 := by
  dsimp only [CjWith]
  have h1 : (27 : Fin (24 + 24)).val ∉ idx 1 := by decide
  have h2 : (27 : Fin (24 + 24)).val ∉ idx 2 := by decide
  have h3 : (27 : Fin (24 + 24)).val ∉ idx 3 := by decide
  have h4 : (27 : Fin (24 + 24)).val ∉ idx 4 := by decide
  have h5 : (27 : Fin (24 + 24)).val ∉ idx 5 := by decide
  have h6 : (27 : Fin (24 + 24)).val ∉ idx 6 := by decide
  have h7 : (27 : Fin (24 + 24)).val ∉ idx 7 := by decide
  rw [Fin.sum_univ_eight,
      if_neg (fun h => hc h.2),
      if_neg (fun h => h1 h.1),
      if_neg (fun h => h2 h.1),
      if_neg (fun h => h3 h.1),
      if_neg (fun h => h4 h.1),
      if_neg (fun h => h5 h.1),
      if_neg (fun h => h6 h.1),
      if_neg (fun h => h7 h.1)]
  ring

private theorem cj_eq_of_g0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0)
    (l : Fin 8) (r c : Fin (24 + 24)) (q : ℚ)
    (hr0 : r.val ∈ idx 0) (hc0 : c.val ∈ idx 0)
    (hr1 : r.val ∉ idx 1) (hr2 : r.val ∉ idx 2)
    (hr3 : r.val ∉ idx 3) (hr4 : r.val ∉ idx 4)
    (hr5 : r.val ∉ idx 5) (hr6 : r.val ∉ idx 6)
    (hr7 : r.val ∉ idx 7)
    (hq : (((raw0.getD l.val []).getD ((idx 0).idxOf r.val) []).getD
      ((idx 0).idxOf c.val) 0) = q) :
    CjWith raw l r c = (q : ℝ) := by
  dsimp only [CjWith]
  rw [Fin.sum_univ_eight,
      if_pos ⟨hr0, hc0⟩,
      if_neg (fun h => hr1 h.1),
      if_neg (fun h => hr2 h.1),
      if_neg (fun h => hr3 h.1),
      if_neg (fun h => hr4 h.1),
      if_neg (fun h => hr5 h.1),
      if_neg (fun h => hr6 h.1),
      if_neg (fun h => hr7 h.1),
      hraw0, hq]
  ring

private theorem A48_apply (raw : Fin 8 → List (List (List ℚ))) (z : ℝ) (r c : Fin (24 + 24)) :
    A48With raw z r c =
      d z ^ 7 * CjWith raw 0 r c +
      (e z * d z ^ 6) * CjWith raw 1 r c +
      (e z ^ 2 * d z ^ 5) * CjWith raw 2 r c +
      (e z ^ 3 * d z ^ 4) * CjWith raw 3 r c +
      (e z ^ 4 * d z ^ 3) * CjWith raw 4 r c +
      (e z ^ 5 * d z ^ 2) * CjWith raw 5 r c +
      (e z ^ 6 * d z) * CjWith raw 6 r c +
      e z ^ 7 * CjWith raw 7 r c := by
  simp only [A48With, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod]

private theorem B48_apply (raw : Fin 8 → List (List (List ℚ))) (z : ℝ) (r c : Fin (24 + 24)) :
    B48With raw z r c =
      (2 * d z ^ 7) * CjWith raw 1 r c +
      (4 * e z * d z ^ 6) * CjWith raw 2 r c +
      (6 * e z ^ 2 * d z ^ 5) * CjWith raw 3 r c +
      (8 * e z ^ 3 * d z ^ 4) * CjWith raw 4 r c +
      (10 * e z ^ 4 * d z ^ 3) * CjWith raw 5 r c +
      (12 * e z ^ 5 * d z ^ 2) * CjWith raw 6 r c +
      (14 * e z ^ 6 * d z) * CjWith raw 7 r c := by
  simp only [B48With, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  norm_num [Fin.coe_ofNat_eq_mod]

private theorem A48_row27_zero (raw : Fin 8 → List (List (List ℚ))) (z : ℝ)
    (c : Fin (24 + 24)) (hc : c.val ∉ idx 0) :
    A48With raw z 27 c = 0 := by
  rw [A48_apply, cj_row27_zero raw 0 c hc, cj_row27_zero raw 1 c hc, cj_row27_zero raw 2 c hc,
      cj_row27_zero raw 3 c hc, cj_row27_zero raw 4 c hc, cj_row27_zero raw 5 c hc,
      cj_row27_zero raw 6 c hc, cj_row27_zero raw 7 c hc]
  ring

private theorem A48_mul_row27 (raw : Fin 8 → List (List (List ℚ))) (z : ℝ)
    (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (j : Fin (24 + 24)) :
    (A48With raw z * M) 27 j =
      A48With raw z 27 0 * M 0 j +
      A48With raw z 27 9 * M 9 j +
      A48With raw z 27 14 * M 14 j +
      A48With raw z 27 16 * M 16 j +
      A48With raw z 27 27 * M 27 j +
      A48With raw z 27 37 * M 37 j +
      A48With raw z 27 41 * M 41 j +
      A48With raw z 27 42 * M 42 j := by
  rw [Matrix.mul_apply]
  exact sum_fin48_of_support_g0 (fun c => A48With raw z 27 c * M c j) (fun c hc => by
    dsimp only
    rw [A48_row27_zero raw z c hc, zero_mul])

private theorem A48_of_g0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0)
    (z : ℝ) (r c : Fin (24 + 24))
    (q0 q1 q2 q3 q4 q5 q6 q7 : ℚ)
    (hr0 : r.val ∈ idx 0)
    (hc0 : c.val ∈ idx 0)
    (hr1 : r.val ∉ idx 1)
    (hr2 : r.val ∉ idx 2)
    (hr3 : r.val ∉ idx 3)
    (hr4 : r.val ∉ idx 4)
    (hr5 : r.val ∉ idx 5)
    (hr6 : r.val ∉ idx 6)
    (hr7 : r.val ∉ idx 7)
    (hq0 : (((raw0.getD 0 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q0)
    (hq1 : (((raw0.getD 1 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q1)
    (hq2 : (((raw0.getD 2 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q2)
    (hq3 : (((raw0.getD 3 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q3)
    (hq4 : (((raw0.getD 4 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q4)
    (hq5 : (((raw0.getD 5 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q5)
    (hq6 : (((raw0.getD 6 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q6)
    (hq7 : (((raw0.getD 7 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q7) :
    A48With raw z r c =
      d z ^ 7 * (q0 : ℝ) +
      (e z * d z ^ 6) * (q1 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (q2 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (q3 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (q4 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (q5 : ℝ) +
      (e z ^ 6 * d z) * (q6 : ℝ) +
      e z ^ 7 * (q7 : ℝ) := by
  rw [A48_apply,
      cj_eq_of_g0 raw hraw0 0 r c q0 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq0,
      cj_eq_of_g0 raw hraw0 1 r c q1 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq1,
      cj_eq_of_g0 raw hraw0 2 r c q2 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq2,
      cj_eq_of_g0 raw hraw0 3 r c q3 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq3,
      cj_eq_of_g0 raw hraw0 4 r c q4 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq4,
      cj_eq_of_g0 raw hraw0 5 r c q5 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq5,
      cj_eq_of_g0 raw hraw0 6 r c q6 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq6,
      cj_eq_of_g0 raw hraw0 7 r c q7 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq7]

private theorem B48_of_g0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0)
    (z : ℝ) (r c : Fin (24 + 24))
    (q1 q2 q3 q4 q5 q6 q7 : ℚ)
    (hr0 : r.val ∈ idx 0)
    (hc0 : c.val ∈ idx 0)
    (hr1 : r.val ∉ idx 1)
    (hr2 : r.val ∉ idx 2)
    (hr3 : r.val ∉ idx 3)
    (hr4 : r.val ∉ idx 4)
    (hr5 : r.val ∉ idx 5)
    (hr6 : r.val ∉ idx 6)
    (hr7 : r.val ∉ idx 7)
    (hq1 : (((raw0.getD 1 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q1)
    (hq2 : (((raw0.getD 2 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q2)
    (hq3 : (((raw0.getD 3 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q3)
    (hq4 : (((raw0.getD 4 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q4)
    (hq5 : (((raw0.getD 5 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q5)
    (hq6 : (((raw0.getD 6 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q6)
    (hq7 : (((raw0.getD 7 []).getD ((idx 0).idxOf r.val) []).getD ((idx 0).idxOf c.val) 0) = q7) :
    B48With raw z r c =
      (2 * d z ^ 7) * (q1 : ℝ) +
      (4 * e z * d z ^ 6) * (q2 : ℝ) +
      (6 * e z ^ 2 * d z ^ 5) * (q3 : ℝ) +
      (8 * e z ^ 3 * d z ^ 4) * (q4 : ℝ) +
      (10 * e z ^ 4 * d z ^ 3) * (q5 : ℝ) +
      (12 * e z ^ 5 * d z ^ 2) * (q6 : ℝ) +
      (14 * e z ^ 6 * d z) * (q7 : ℝ) := by
  rw [B48_apply,
      cj_eq_of_g0 raw hraw0 1 r c q1 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq1,
      cj_eq_of_g0 raw hraw0 2 r c q2 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq2,
      cj_eq_of_g0 raw hraw0 3 r c q3 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq3,
      cj_eq_of_g0 raw hraw0 4 r c q4 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq4,
      cj_eq_of_g0 raw hraw0 5 r c q5 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq5,
      cj_eq_of_g0 raw hraw0 6 r c q6 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq6,
      cj_eq_of_g0 raw hraw0 7 r c q7 hr0 hc0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hq7]

private theorem A48_27_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 27 0 =
      d z ^ 7 * (25061 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-59509 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-26619 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-12507 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (1167 / 250000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (3943 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (98 / 15625 : ℝ) +
      e z ^ 7 * (1241 / 250000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 27 0 (25061 / 1000000 : ℚ) (-59509 / 1000000 : ℚ) (-26619 / 1000000 : ℚ) (-12507 / 1000000 : ℚ) (1167 / 250000 : ℚ) (3943 / 1000000 : ℚ) (98 / 15625 : ℚ) (1241 / 250000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_27_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 27 9 =
      d z ^ 7 * (-27071 / 250000 : ℝ) +
      (e z * d z ^ 6) * (214281 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (33713 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (59857 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-72843 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-2577 / 100000 : ℝ) +
      (e z ^ 6 * d z) * (-48439 / 1000000 : ℝ) +
      e z ^ 7 * (-30411 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 27 9 (-27071 / 250000 : ℚ) (214281 / 1000000 : ℚ) (33713 / 1000000 : ℚ) (59857 / 1000000 : ℚ) (-72843 / 1000000 : ℚ) (-2577 / 100000 : ℚ) (-48439 / 1000000 : ℚ) (-30411 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_27_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 27 14 =
      d z ^ 7 * (22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (-4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (863 / 125000 : ℝ) +
      e z ^ 7 * (-1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 27 14 (22527 / 200000 : ℚ) (-4213 / 62500 : ℚ) (-5047 / 500000 : ℚ) (-44533 / 1000000 : ℚ) (16459 / 1000000 : ℚ) (-5393 / 1000000 : ℚ) (863 / 125000 : ℚ) (-1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_27_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 27 16 =
      d z ^ 7 * (-22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-863 / 125000 : ℝ) +
      e z ^ 7 * (1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 27 16 (-22527 / 200000 : ℚ) (4213 / 62500 : ℚ) (5047 / 500000 : ℚ) (44533 / 1000000 : ℚ) (-16459 / 1000000 : ℚ) (5393 / 1000000 : ℚ) (-863 / 125000 : ℚ) (1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_27_27 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 27 27 =
      d z ^ 7 * (-25061 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (59509 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (26619 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (12507 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-1167 / 250000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-3943 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-98 / 15625 : ℝ) +
      e z ^ 7 * (-1241 / 250000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 27 27 (-25061 / 1000000 : ℚ) (59509 / 1000000 : ℚ) (26619 / 1000000 : ℚ) (12507 / 1000000 : ℚ) (-1167 / 250000 : ℚ) (-3943 / 1000000 : ℚ) (-98 / 15625 : ℚ) (-1241 / 250000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_27_37 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 27 37 =
      d z ^ 7 * (22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (-4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (863 / 125000 : ℝ) +
      e z ^ 7 * (-1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 27 37 (22527 / 200000 : ℚ) (-4213 / 62500 : ℚ) (-5047 / 500000 : ℚ) (-44533 / 1000000 : ℚ) (16459 / 1000000 : ℚ) (-5393 / 1000000 : ℚ) (863 / 125000 : ℚ) (-1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_27_41 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 27 41 =
      d z ^ 7 * (22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (-4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (863 / 125000 : ℝ) +
      e z ^ 7 * (-1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 27 41 (22527 / 200000 : ℚ) (-4213 / 62500 : ℚ) (-5047 / 500000 : ℚ) (-44533 / 1000000 : ℚ) (16459 / 1000000 : ℚ) (-5393 / 1000000 : ℚ) (863 / 125000 : ℚ) (-1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_27_42 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 27 42 =
      d z ^ 7 * (-27071 / 250000 : ℝ) +
      (e z * d z ^ 6) * (214281 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (33713 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (59857 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-72843 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-2577 / 100000 : ℝ) +
      (e z ^ 6 * d z) * (-48439 / 1000000 : ℝ) +
      e z ^ 7 * (-30411 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 27 42 (-27071 / 250000 : ℚ) (214281 / 1000000 : ℚ) (33713 / 1000000 : ℚ) (59857 / 1000000 : ℚ) (-72843 / 1000000 : ℚ) (-2577 / 100000 : ℚ) (-48439 / 1000000 : ℚ) (-30411 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_0_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 0 0 =
      d z ^ 7 * (-25061 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (59509 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (26619 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (12507 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-1167 / 250000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-3943 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-98 / 15625 : ℝ) +
      e z ^ 7 * (-1241 / 250000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 0 0 (-25061 / 1000000 : ℚ) (59509 / 1000000 : ℚ) (26619 / 1000000 : ℚ) (12507 / 1000000 : ℚ) (-1167 / 250000 : ℚ) (-3943 / 1000000 : ℚ) (-98 / 15625 : ℚ) (-1241 / 250000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_9_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 9 0 =
      d z ^ 7 * (27071 / 250000 : ℝ) +
      (e z * d z ^ 6) * (-214281 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-33713 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-59857 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (72843 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (2577 / 100000 : ℝ) +
      (e z ^ 6 * d z) * (48439 / 1000000 : ℝ) +
      e z ^ 7 * (30411 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 9 0 (27071 / 250000 : ℚ) (-214281 / 1000000 : ℚ) (-33713 / 1000000 : ℚ) (-59857 / 1000000 : ℚ) (72843 / 1000000 : ℚ) (2577 / 100000 : ℚ) (48439 / 1000000 : ℚ) (30411 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_14_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 14 0 =
      d z ^ 7 * (-22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-863 / 125000 : ℝ) +
      e z ^ 7 * (1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 14 0 (-22527 / 200000 : ℚ) (4213 / 62500 : ℚ) (5047 / 500000 : ℚ) (44533 / 1000000 : ℚ) (-16459 / 1000000 : ℚ) (5393 / 1000000 : ℚ) (-863 / 125000 : ℚ) (1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_16_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 16 0 =
      d z ^ 7 * (22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (-4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (863 / 125000 : ℝ) +
      e z ^ 7 * (-1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 16 0 (22527 / 200000 : ℚ) (-4213 / 62500 : ℚ) (-5047 / 500000 : ℚ) (-44533 / 1000000 : ℚ) (16459 / 1000000 : ℚ) (-5393 / 1000000 : ℚ) (863 / 125000 : ℚ) (-1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_37_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 37 0 =
      d z ^ 7 * (-22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-863 / 125000 : ℝ) +
      e z ^ 7 * (1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 37 0 (-22527 / 200000 : ℚ) (4213 / 62500 : ℚ) (5047 / 500000 : ℚ) (44533 / 1000000 : ℚ) (-16459 / 1000000 : ℚ) (5393 / 1000000 : ℚ) (-863 / 125000 : ℚ) (1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_41_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 41 0 =
      d z ^ 7 * (-22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-863 / 125000 : ℝ) +
      e z ^ 7 * (1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 41 0 (-22527 / 200000 : ℚ) (4213 / 62500 : ℚ) (5047 / 500000 : ℚ) (44533 / 1000000 : ℚ) (-16459 / 1000000 : ℚ) (5393 / 1000000 : ℚ) (-863 / 125000 : ℚ) (1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_42_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 42 0 =
      d z ^ 7 * (27071 / 250000 : ℝ) +
      (e z * d z ^ 6) * (-214281 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-33713 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-59857 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (72843 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (2577 / 100000 : ℝ) +
      (e z ^ 6 * d z) * (48439 / 1000000 : ℝ) +
      e z ^ 7 * (30411 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 42 0 (27071 / 250000 : ℚ) (-214281 / 1000000 : ℚ) (-33713 / 1000000 : ℚ) (-59857 / 1000000 : ℚ) (72843 / 1000000 : ℚ) (2577 / 100000 : ℚ) (48439 / 1000000 : ℚ) (30411 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_0_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 0 9 =
      d z ^ 7 * (27071 / 250000 : ℝ) +
      (e z * d z ^ 6) * (-214281 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-33713 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-59857 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (72843 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (2577 / 100000 : ℝ) +
      (e z ^ 6 * d z) * (48439 / 1000000 : ℝ) +
      e z ^ 7 * (30411 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 0 9 (27071 / 250000 : ℚ) (-214281 / 1000000 : ℚ) (-33713 / 1000000 : ℚ) (-59857 / 1000000 : ℚ) (72843 / 1000000 : ℚ) (2577 / 100000 : ℚ) (48439 / 1000000 : ℚ) (30411 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_9_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 9 9 =
      d z ^ 7 * (134731 / 500000 : ℝ) +
      (e z * d z ^ 6) * (486087 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-431311 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (792249 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-112287 / 200000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (1419 / 6250 : ℝ) +
      (e z ^ 6 * d z) * (-11751 / 100000 : ℝ) +
      e z ^ 7 * (18111 / 250000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 9 9 (134731 / 500000 : ℚ) (486087 / 1000000 : ℚ) (-431311 / 500000 : ℚ) (792249 / 1000000 : ℚ) (-112287 / 200000 : ℚ) (1419 / 6250 : ℚ) (-11751 / 100000 : ℚ) (18111 / 250000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_14_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 14 9 =
      d z ^ 7 * (-25911 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-48017 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (58747 / 125000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-79573 / 200000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (138297 / 500000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-97863 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (932 / 15625 : ℝ) +
      e z ^ 7 * (-29149 / 500000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 14 9 (-25911 / 1000000 : ℚ) (-48017 / 200000 : ℚ) (58747 / 125000 : ℚ) (-79573 / 200000 : ℚ) (138297 / 500000 : ℚ) (-97863 / 1000000 : ℚ) (932 / 15625 : ℚ) (-29149 / 500000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_16_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 16 9 =
      d z ^ 7 * (25911 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (48017 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-58747 / 125000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (79573 / 200000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-138297 / 500000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (97863 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-932 / 15625 : ℝ) +
      e z ^ 7 * (29149 / 500000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 16 9 (25911 / 1000000 : ℚ) (48017 / 200000 : ℚ) (-58747 / 125000 : ℚ) (79573 / 200000 : ℚ) (-138297 / 500000 : ℚ) (97863 / 1000000 : ℚ) (-932 / 15625 : ℚ) (29149 / 500000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_37_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 37 9 =
      d z ^ 7 * (-25911 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-48017 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (58747 / 125000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-79573 / 200000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (138297 / 500000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-97863 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (932 / 15625 : ℝ) +
      e z ^ 7 * (-29149 / 500000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 37 9 (-25911 / 1000000 : ℚ) (-48017 / 200000 : ℚ) (58747 / 125000 : ℚ) (-79573 / 200000 : ℚ) (138297 / 500000 : ℚ) (-97863 / 1000000 : ℚ) (932 / 15625 : ℚ) (-29149 / 500000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_41_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 41 9 =
      d z ^ 7 * (-25911 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-48017 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (58747 / 125000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-79573 / 200000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (138297 / 500000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-97863 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (932 / 15625 : ℝ) +
      e z ^ 7 * (-29149 / 500000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 41 9 (-25911 / 1000000 : ℚ) (-48017 / 200000 : ℚ) (58747 / 125000 : ℚ) (-79573 / 200000 : ℚ) (138297 / 500000 : ℚ) (-97863 / 1000000 : ℚ) (932 / 15625 : ℚ) (-29149 / 500000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_42_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 42 9 =
      d z ^ 7 * (134731 / 500000 : ℝ) +
      (e z * d z ^ 6) * (486087 / 1000000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-431311 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (792249 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-112287 / 200000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (1419 / 6250 : ℝ) +
      (e z ^ 6 * d z) * (-11751 / 100000 : ℝ) +
      e z ^ 7 * (18111 / 250000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 42 9 (134731 / 500000 : ℚ) (486087 / 1000000 : ℚ) (-431311 / 500000 : ℚ) (792249 / 1000000 : ℚ) (-112287 / 200000 : ℚ) (1419 / 6250 : ℚ) (-11751 / 100000 : ℚ) (18111 / 250000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_0_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 0 14 =
      d z ^ 7 * (-22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-863 / 125000 : ℝ) +
      e z ^ 7 * (1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 0 14 (-22527 / 200000 : ℚ) (4213 / 62500 : ℚ) (5047 / 500000 : ℚ) (44533 / 1000000 : ℚ) (-16459 / 1000000 : ℚ) (5393 / 1000000 : ℚ) (-863 / 125000 : ℚ) (1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_9_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 9 14 =
      d z ^ 7 * (-25911 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-48017 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (58747 / 125000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-79573 / 200000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (138297 / 500000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-97863 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (932 / 15625 : ℝ) +
      e z ^ 7 * (-29149 / 500000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 9 14 (-25911 / 1000000 : ℚ) (-48017 / 200000 : ℚ) (58747 / 125000 : ℚ) (-79573 / 200000 : ℚ) (138297 / 500000 : ℚ) (-97863 / 1000000 : ℚ) (932 / 15625 : ℚ) (-29149 / 500000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_14_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 14 14 =
      d z ^ 7 * (-9411 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (26939 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-246317 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (205049 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-130493 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5019 / 125000 : ℝ) +
      (e z ^ 6 * d z) * (-45601 / 1000000 : ℝ) +
      e z ^ 7 * (5313 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 14 14 (-9411 / 1000000 : ℚ) (26939 / 200000 : ℚ) (-246317 / 1000000 : ℚ) (205049 / 1000000 : ℚ) (-130493 / 1000000 : ℚ) (5019 / 125000 : ℚ) (-45601 / 1000000 : ℚ) (5313 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_16_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 16 14 =
      d z ^ 7 * (9411 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-26939 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (246317 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-205049 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (130493 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5019 / 125000 : ℝ) +
      (e z ^ 6 * d z) * (45601 / 1000000 : ℝ) +
      e z ^ 7 * (-5313 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 16 14 (9411 / 1000000 : ℚ) (-26939 / 200000 : ℚ) (246317 / 1000000 : ℚ) (-205049 / 1000000 : ℚ) (130493 / 1000000 : ℚ) (-5019 / 125000 : ℚ) (45601 / 1000000 : ℚ) (-5313 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_37_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 37 14 =
      d z ^ 7 * (-9411 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (26939 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-246317 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (205049 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-130493 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5019 / 125000 : ℝ) +
      (e z ^ 6 * d z) * (-45601 / 1000000 : ℝ) +
      e z ^ 7 * (5313 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 37 14 (-9411 / 1000000 : ℚ) (26939 / 200000 : ℚ) (-246317 / 1000000 : ℚ) (205049 / 1000000 : ℚ) (-130493 / 1000000 : ℚ) (5019 / 125000 : ℚ) (-45601 / 1000000 : ℚ) (5313 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_41_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 41 14 =
      d z ^ 7 * (-9411 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (26939 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-246317 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (205049 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-130493 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5019 / 125000 : ℝ) +
      (e z ^ 6 * d z) * (-45601 / 1000000 : ℝ) +
      e z ^ 7 * (5313 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 41 14 (-9411 / 1000000 : ℚ) (26939 / 200000 : ℚ) (-246317 / 1000000 : ℚ) (205049 / 1000000 : ℚ) (-130493 / 1000000 : ℚ) (5019 / 125000 : ℚ) (-45601 / 1000000 : ℚ) (5313 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_42_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 42 14 =
      d z ^ 7 * (-25911 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-48017 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (58747 / 125000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-79573 / 200000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (138297 / 500000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-97863 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (932 / 15625 : ℝ) +
      e z ^ 7 * (-29149 / 500000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 42 14 (-25911 / 1000000 : ℚ) (-48017 / 200000 : ℚ) (58747 / 125000 : ℚ) (-79573 / 200000 : ℚ) (138297 / 500000 : ℚ) (-97863 / 1000000 : ℚ) (932 / 15625 : ℚ) (-29149 / 500000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_0_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 0 16 =
      d z ^ 7 * (22527 / 200000 : ℝ) +
      (e z * d z ^ 6) * (-4213 / 62500 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-5047 / 500000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-44533 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (16459 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5393 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (863 / 125000 : ℝ) +
      e z ^ 7 * (-1451 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 0 16 (22527 / 200000 : ℚ) (-4213 / 62500 : ℚ) (-5047 / 500000 : ℚ) (-44533 / 1000000 : ℚ) (16459 / 1000000 : ℚ) (-5393 / 1000000 : ℚ) (863 / 125000 : ℚ) (-1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_9_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 9 16 =
      d z ^ 7 * (25911 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (48017 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-58747 / 125000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (79573 / 200000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-138297 / 500000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (97863 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-932 / 15625 : ℝ) +
      e z ^ 7 * (29149 / 500000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 9 16 (25911 / 1000000 : ℚ) (48017 / 200000 : ℚ) (-58747 / 125000 : ℚ) (79573 / 200000 : ℚ) (-138297 / 500000 : ℚ) (97863 / 1000000 : ℚ) (-932 / 15625 : ℚ) (29149 / 500000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_14_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 14 16 =
      d z ^ 7 * (9411 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-26939 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (246317 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-205049 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (130493 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5019 / 125000 : ℝ) +
      (e z ^ 6 * d z) * (45601 / 1000000 : ℝ) +
      e z ^ 7 * (-5313 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 14 16 (9411 / 1000000 : ℚ) (-26939 / 200000 : ℚ) (246317 / 1000000 : ℚ) (-205049 / 1000000 : ℚ) (130493 / 1000000 : ℚ) (-5019 / 125000 : ℚ) (45601 / 1000000 : ℚ) (-5313 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_16_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 16 16 =
      d z ^ 7 * (-9411 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (26939 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-246317 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (205049 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-130493 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (5019 / 125000 : ℝ) +
      (e z ^ 6 * d z) * (-45601 / 1000000 : ℝ) +
      e z ^ 7 * (5313 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 16 16 (-9411 / 1000000 : ℚ) (26939 / 200000 : ℚ) (-246317 / 1000000 : ℚ) (205049 / 1000000 : ℚ) (-130493 / 1000000 : ℚ) (5019 / 125000 : ℚ) (-45601 / 1000000 : ℚ) (5313 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_37_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 37 16 =
      d z ^ 7 * (9411 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-26939 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (246317 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-205049 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (130493 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5019 / 125000 : ℝ) +
      (e z ^ 6 * d z) * (45601 / 1000000 : ℝ) +
      e z ^ 7 * (-5313 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 37 16 (9411 / 1000000 : ℚ) (-26939 / 200000 : ℚ) (246317 / 1000000 : ℚ) (-205049 / 1000000 : ℚ) (130493 / 1000000 : ℚ) (-5019 / 125000 : ℚ) (45601 / 1000000 : ℚ) (-5313 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_41_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 41 16 =
      d z ^ 7 * (9411 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (-26939 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (246317 / 1000000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (-205049 / 1000000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (130493 / 1000000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (-5019 / 125000 : ℝ) +
      (e z ^ 6 * d z) * (45601 / 1000000 : ℝ) +
      e z ^ 7 * (-5313 / 1000000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 41 16 (9411 / 1000000 : ℚ) (-26939 / 200000 : ℚ) (246317 / 1000000 : ℚ) (-205049 / 1000000 : ℚ) (130493 / 1000000 : ℚ) (-5019 / 125000 : ℚ) (45601 / 1000000 : ℚ) (-5313 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem A48_42_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    A48With raw z 42 16 =
      d z ^ 7 * (25911 / 1000000 : ℝ) +
      (e z * d z ^ 6) * (48017 / 200000 : ℝ) +
      (e z ^ 2 * d z ^ 5) * (-58747 / 125000 : ℝ) +
      (e z ^ 3 * d z ^ 4) * (79573 / 200000 : ℝ) +
      (e z ^ 4 * d z ^ 3) * (-138297 / 500000 : ℝ) +
      (e z ^ 5 * d z ^ 2) * (97863 / 1000000 : ℝ) +
      (e z ^ 6 * d z) * (-932 / 15625 : ℝ) +
      e z ^ 7 * (29149 / 500000 : ℝ) := by
  rw [A48_of_g0 raw hraw0 z 42 16 (25911 / 1000000 : ℚ) (48017 / 200000 : ℚ) (-58747 / 125000 : ℚ) (79573 / 200000 : ℚ) (-138297 / 500000 : ℚ) (97863 / 1000000 : ℚ) (-932 / 15625 : ℚ) (29149 / 500000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl]
  norm_num

private theorem B48_27_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    B48With raw z 27 0 =
      (2 * d z ^ 7) * (-59509 / 1000000 : ℝ) +
      (4 * e z * d z ^ 6) * (-26619 / 1000000 : ℝ) +
      (6 * e z ^ 2 * d z ^ 5) * (-12507 / 1000000 : ℝ) +
      (8 * e z ^ 3 * d z ^ 4) * (1167 / 250000 : ℝ) +
      (10 * e z ^ 4 * d z ^ 3) * (3943 / 1000000 : ℝ) +
      (12 * e z ^ 5 * d z ^ 2) * (98 / 15625 : ℝ) +
      (14 * e z ^ 6 * d z) * (1241 / 250000 : ℝ) := by
  rw [B48_of_g0 raw hraw0 z 27 0 (-59509 / 1000000 : ℚ) (-26619 / 1000000 : ℚ) (-12507 / 1000000 : ℚ) (1167 / 250000 : ℚ) (3943 / 1000000 : ℚ) (98 / 15625 : ℚ) (1241 / 250000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem B48_27_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    B48With raw z 27 9 =
      (2 * d z ^ 7) * (214281 / 1000000 : ℝ) +
      (4 * e z * d z ^ 6) * (33713 / 1000000 : ℝ) +
      (6 * e z ^ 2 * d z ^ 5) * (59857 / 1000000 : ℝ) +
      (8 * e z ^ 3 * d z ^ 4) * (-72843 / 1000000 : ℝ) +
      (10 * e z ^ 4 * d z ^ 3) * (-2577 / 100000 : ℝ) +
      (12 * e z ^ 5 * d z ^ 2) * (-48439 / 1000000 : ℝ) +
      (14 * e z ^ 6 * d z) * (-30411 / 1000000 : ℝ) := by
  rw [B48_of_g0 raw hraw0 z 27 9 (214281 / 1000000 : ℚ) (33713 / 1000000 : ℚ) (59857 / 1000000 : ℚ) (-72843 / 1000000 : ℚ) (-2577 / 100000 : ℚ) (-48439 / 1000000 : ℚ) (-30411 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem B48_27_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    B48With raw z 27 14 =
      (2 * d z ^ 7) * (-4213 / 62500 : ℝ) +
      (4 * e z * d z ^ 6) * (-5047 / 500000 : ℝ) +
      (6 * e z ^ 2 * d z ^ 5) * (-44533 / 1000000 : ℝ) +
      (8 * e z ^ 3 * d z ^ 4) * (16459 / 1000000 : ℝ) +
      (10 * e z ^ 4 * d z ^ 3) * (-5393 / 1000000 : ℝ) +
      (12 * e z ^ 5 * d z ^ 2) * (863 / 125000 : ℝ) +
      (14 * e z ^ 6 * d z) * (-1451 / 1000000 : ℝ) := by
  rw [B48_of_g0 raw hraw0 z 27 14 (-4213 / 62500 : ℚ) (-5047 / 500000 : ℚ) (-44533 / 1000000 : ℚ) (16459 / 1000000 : ℚ) (-5393 / 1000000 : ℚ) (863 / 125000 : ℚ) (-1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl]
  norm_num
private theorem B48_27_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    B48With raw z 27 16 =
      (2 * d z ^ 7) * (4213 / 62500 : ℝ) +
      (4 * e z * d z ^ 6) * (5047 / 500000 : ℝ) +
      (6 * e z ^ 2 * d z ^ 5) * (44533 / 1000000 : ℝ) +
      (8 * e z ^ 3 * d z ^ 4) * (-16459 / 1000000 : ℝ) +
      (10 * e z ^ 4 * d z ^ 3) * (5393 / 1000000 : ℝ) +
      (12 * e z ^ 5 * d z ^ 2) * (-863 / 125000 : ℝ) +
      (14 * e z ^ 6 * d z) * (1451 / 1000000 : ℝ) := by
  rw [B48_of_g0 raw hraw0 z 27 16 (4213 / 62500 : ℚ) (5047 / 500000 : ℚ) (44533 / 1000000 : ℚ) (-16459 / 1000000 : ℚ) (5393 / 1000000 : ℚ) (-863 / 125000 : ℚ) (1451 / 1000000 : ℚ) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl rfl]
  norm_num

private theorem one_ir (r q : Fin 24) :
    (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (Fin.natAdd 24 r) (Fin.castAdd 24 q) = 0 := by
  rw [Matrix.one_apply, if_neg]
  intro h
  have := congrArg Fin.val h
  simp [Fin.natAdd, Fin.castAdd] at this
  omega

private theorem rho_ir (M : Matrix (Fin 24) (Fin 24) ℂ) (r q : Fin 24) :
    rho M (Fin.natAdd 24 r) (Fin.castAdd 24 q) = (M r q).im := by
  unfold rho
  rw [Fin.addCases_right, Fin.addCases_left]

private theorem rho_lift_ir (A : Mat24) (r q : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift A) (Fin.natAdd 24 r) (Fin.castAdd 24 q) = 0 := by
  rw [rho_ir]
  simp [CPhysOutputHermitianSymmetries134.lift]

@[simp] private theorem cons_val_two_3 {α : Type*} (x : α) (u : Fin 2 → α) :
    Matrix.vecCons x u 2 = u 1 := rfl
@[simp] private theorem cons_val_two_4 {α : Type*} (x : α) (u : Fin 3 → α) :
    Matrix.vecCons x u 2 = u 1 := rfl
@[simp] private theorem cons_val_two_5 {α : Type*} (x : α) (u : Fin 4 → α) :
    Matrix.vecCons x u 2 = u 1 := rfl
@[simp] private theorem cons_val_two_6 {α : Type*} (x : α) (u : Fin 5 → α) :
    Matrix.vecCons x u 2 = u 1 := rfl
@[simp] private theorem cons_val_two_7 {α : Type*} (x : α) (u : Fin 6 → α) :
    Matrix.vecCons x u 2 = u 1 := rfl
@[simp] private theorem cons_val_two_8 {α : Type*} (x : α) (u : Fin 7 → α) :
    Matrix.vecCons x u 2 = u 1 := rfl

private theorem adT_zero (f : Fin 3) : adT 0 f = 0 := by
  fin_cases f <;> rfl

private theorem adT_one (f : Fin 3) : adT 1 f = if f = 2 then -1 else 0 := by
  change adT (Fin.succ 0) f = if f = 2 then -1 else 0
  fin_cases f <;> norm_num [adT, Fin.ext_iff, Fin.coe_ofNat_eq_mod, -Fin.succ_one_eq_two]

private theorem adT_two (f : Fin 3) : adT 2 f = if f = 1 then 1 else 0 := by
  change adT (Fin.succ (Fin.succ 0)) f = if f = 1 then 1 else 0
  fin_cases f <;> norm_num [adT, Fin.ext_iff, Fin.coe_ofNat_eq_mod, -Fin.succ_one_eq_two]

private theorem j_row0 (s : Fin 8) : j 0 s = 0 := by
  simp only [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ,
    Matrix.cons_val_zero]
  fin_cases s <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

private theorem j_row1 (s : Fin 8) : j 1 s = 0 := by
  change j (Fin.succ 0) s = 0
  simp only [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ,
    Matrix.cons_val_zero]
  fin_cases s <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

private theorem j_row3 (s : Fin 8) : j 3 s = if s = 6 then -1 else 0 := by
  change j (Fin.succ (Fin.succ (Fin.succ 0))) s = if s = 6 then -1 else 0
  simp only [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ,
    Matrix.cons_val_zero]
  fin_cases s <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

private theorem j_row4 (s : Fin 8) : j 4 s = 0 := by
  change j (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) s = 0
  simp only [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ,
    Matrix.cons_val_zero]
  fin_cases s <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

private theorem j_row5 (s : Fin 8) : j 5 s = 0 := by
  change j (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) s = 0
  simp only [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ,
    Matrix.cons_val_zero]
  fin_cases s <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

private theorem j_row6 (s : Fin 8) : j 6 s = if s = 3 then 1 else 0 := by
  change j (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))) s = if s = 3 then 1 else 0
  simp only [j, Nx, Nw, Kmat0, Kmat1, signedMatrix, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ,
    Matrix.cons_val_zero]
  fin_cases s <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

private theorem L_row3 (q : Fin 24) : L 3 q = 0 := by
  have hf : fibre (3 : Fin 24) = 0 := rfl
  simp [L, kr, hf, adT_zero]

private theorem G_row0 (q : Fin 24) : G 0 q = 0 := by
  have hs : slot (0 : Fin 24) = 0 := rfl
  have hf : fibre (0 : Fin 24) = 0 := rfl
  simp [G, L, kr, hs, hf, j_row0, adT_zero]

private theorem G_row3 (q : Fin 24) : G 3 q = 0 := by
  have hs : slot (3 : Fin 24) = 1 := rfl
  have hf : fibre (3 : Fin 24) = 0 := rfl
  simp [G, L, kr, hs, hf, j_row1, adT_zero]

private theorem lift_L_mul_lift_L_row3 (q : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 3 q = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  simp [CPhysOutputHermitianSymmetries134.lift, L_row3]

private theorem one_sub_I_Gc_mul_lift_L_row3 (q : Fin 24) :
    ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L) 3 q = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  by_cases hm : (3 : Fin 24) = m
  · subst hm
    simp [CPhysOutputHermitianSymmetries134.lift, L_row3]
  · simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Gc, G_row3, hm]

private theorem rho_lift_L_mul_lift_L_row3 (q : Fin 24) :
    rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
      (Fin.natAdd 24 3) (Fin.castAdd 24 q) = 0 := by
  rw [rho_ir, lift_L_mul_lift_L_row3, Complex.zero_im]

private theorem rho_I_one_sub_I_Gc_mul_lift_L_row3 (q : Fin 24) :
    rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
      (Fin.natAdd 24 3) (Fin.castAdd 24 q) = 0 := by
  rw [rho_ir, Matrix.smul_apply, one_sub_I_Gc_mul_lift_L_row3, smul_zero, Complex.zero_im]

private theorem slot_fibre_iff (k r' : Fin 24) :
    (slot k = slot r' ∧ fibre r' = fibre k) ↔ k = r' := by
  constructor
  · rintro ⟨hs, hf⟩
    have hs' : k.val / 3 = r'.val / 3 := congrArg Fin.val hs
    have hf' : r'.val % 3 = k.val % 3 := congrArg Fin.val hf
    exact Fin.ext (by omega)
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem ite_mul_one_ite (P Q : Prop) [Decidable P] [Decidable Q] (a : ℝ) :
    (if P then a else 0) * (if Q then (1 : ℝ) else 0) = if P ∧ Q then a else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem one_ite_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] (a : ℝ) :
    (if P then (1 : ℝ) else 0) * (if Q then a else 0) = if P ∧ Q then a else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem G_row9 (k : Fin 24) : G 9 k = if k = 18 then -1 else 0 := by
  have hs : slot (9 : Fin 24) = 3 := rfl
  have hf : fibre (9 : Fin 24) = 0 := rfl
  rw [G, Matrix.add_apply, L, kr, kr, hs, hf, j_row3, adT_zero, mul_zero, add_zero, Matrix.one_apply,
      ite_mul_one_ite]
  have hiff : (slot k = 6 ∧ (0 : Fin 3) = fibre k) ↔ k = 18 := slot_fibre_iff k 18
  simp only [hiff]

private theorem G_row18 (k : Fin 24) : G 18 k = if k = 9 then 1 else 0 := by
  have hs : slot (18 : Fin 24) = 6 := rfl
  have hf : fibre (18 : Fin 24) = 0 := rfl
  rw [G, Matrix.add_apply, L, kr, kr, hs, hf, j_row6, adT_zero, mul_zero, add_zero, Matrix.one_apply,
      ite_mul_one_ite]
  have hiff : (slot k = 3 ∧ (0 : Fin 3) = fibre k) ↔ k = 9 := slot_fibre_iff k 9
  simp only [hiff]

private theorem G_row13 (k : Fin 24) : G 13 k = if k = 14 then -1 else 0 := by
  have hs : slot (13 : Fin 24) = 4 := rfl
  have hf : fibre (13 : Fin 24) = 1 := rfl
  rw [G, Matrix.add_apply, L, kr, kr, hs, hf, j_row4, adT_one, zero_mul, zero_add, Matrix.one_apply,
      one_ite_mul_ite]
  have hiff : ((4 : Fin 8) = slot k ∧ fibre k = 2) ↔ k = 14 := by
    rw [eq_comm (a := (4 : Fin 8)), eq_comm (a := fibre k)]
    exact slot_fibre_iff k 14
  simp only [hiff]

private theorem G_row14 (k : Fin 24) : G 14 k = if k = 13 then 1 else 0 := by
  have hs : slot (14 : Fin 24) = 4 := rfl
  have hf : fibre (14 : Fin 24) = 2 := rfl
  rw [G, Matrix.add_apply, L, kr, kr, hs, hf, j_row4, adT_two, zero_mul, zero_add, Matrix.one_apply,
      one_ite_mul_ite]
  have hiff : ((4 : Fin 8) = slot k ∧ fibre k = 1) ↔ k = 13 := by
    rw [eq_comm (a := (4 : Fin 8)), eq_comm (a := fibre k)]
    exact slot_fibre_iff k 13
  simp only [hiff]

private theorem G_row16 (k : Fin 24) : G 16 k = if k = 17 then -1 else 0 := by
  have hs : slot (16 : Fin 24) = 5 := rfl
  have hf : fibre (16 : Fin 24) = 1 := rfl
  rw [G, Matrix.add_apply, L, kr, kr, hs, hf, j_row5, adT_one, zero_mul, zero_add, Matrix.one_apply,
      one_ite_mul_ite]
  have hiff : ((5 : Fin 8) = slot k ∧ fibre k = 2) ↔ k = 17 := by
    rw [eq_comm (a := (5 : Fin 8)), eq_comm (a := fibre k)]
    exact slot_fibre_iff k 17
  simp only [hiff]

private theorem G_row17 (k : Fin 24) : G 17 k = if k = 16 then 1 else 0 := by
  have hs : slot (17 : Fin 24) = 5 := rfl
  have hf : fibre (17 : Fin 24) = 2 := rfl
  rw [G, Matrix.add_apply, L, kr, kr, hs, hf, j_row5, adT_two, zero_mul, zero_add, Matrix.one_apply,
      one_ite_mul_ite]
  have hiff : ((5 : Fin 8) = slot k ∧ fibre k = 1) ↔ k = 16 := by
    rw [eq_comm (a := (5 : Fin 8)), eq_comm (a := fibre k)]
    exact slot_fibre_iff k 16
  simp only [hiff]

private theorem mul_row_eq_zero_of_row_zero (r : Fin 24) (hr : ∀ k : Fin 24, G r k = 0)
    (M : Mat24) (q : Fin 24) :
    (G * M) r q = 0 := by
  simp [Matrix.mul_apply, hr]

private theorem G_mul_of_row_ite (r r' : Fin 24) (s : ℝ)
    (hr : ∀ k : Fin 24, G r k = if k = r' then s else 0)
    (M : Mat24) (q : Fin 24) :
    (G * M) r q = s * M r' q := by
  simp only [Matrix.mul_apply, hr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem mode_square_row27 (q : Fin 24) :
    (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 3) (Fin.castAdd 24 q) = 0 := by
  rw [CPhysUnit557ModeBlockCompression275.mode_square_ir, G_row3]
  ring

private theorem lambda_27_castAdd (q : Fin 24) :
    Λ (Fin.natAdd 24 3) (Fin.castAdd 24 q) = 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 3) (Fin.castAdd 24 q) = 0
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir, Matrix.mul_assoc,
      mul_row_eq_zero_of_row_zero 3 G_row3 (G * G) q, G_row3]
  ring

private theorem lambda_27_natAdd (q : Fin 24) :
    Λ (Fin.natAdd 24 3) (Fin.natAdd 24 q) = if (3 : Fin 24) = q then 1 else 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 3) (Fin.natAdd 24 q) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_ii, Matrix.mul_assoc,
      mul_row_eq_zero_of_row_zero 3 G_row3 G q,
      mul_row_eq_zero_of_row_zero 3 G_row3 (G * (G * G)) q]
  ring

private theorem lambda_mul_row27 (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (j : Fin (24 + 24)) :
    (Λ * M) 27 j = M 27 j := by
  rw [idx27_eq, Matrix.mul_apply, Fin.sum_univ_add]
  simp only [lambda_27_castAdd, lambda_27_natAdd, zero_mul, Finset.sum_const_zero, zero_add,
    ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem lambda_0_castAdd (q : Fin 24) :
    Λ (Fin.castAdd 24 0) (Fin.castAdd 24 q) = if (0 : Fin 24) = q then 1 else 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 0) (Fin.castAdd 24 q) = _
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr, Matrix.mul_assoc,
      mul_row_eq_zero_of_row_zero 0 G_row0 G q,
      mul_row_eq_zero_of_row_zero 0 G_row0 (G * (G * G)) q]
  ring

private theorem lambda_rr_of_pair (r r' : Fin 24) (s : ℝ) (hss : s * s = 1)
    (hr : ∀ k : Fin 24, G r k = if k = r' then s else 0)
    (hr' : ∀ k : Fin 24, G r' k = if k = r then -s else 0)
    (q : Fin 24) :
    Λ (Fin.castAdd 24 r) (Fin.castAdd 24 q) = if r = q then 1 else 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.castAdd 24 r) (Fin.castAdd 24 q) = _
  have hG2 : (G * G) r q = s * G r' q := G_mul_of_row_ite r r' s hr G q
  have hG4 : ((G * G) * (G * G)) r q = -(s * s * s * G r' q) := by
    rw [Matrix.mul_assoc, G_mul_of_row_ite r r' s hr (G * (G * G)) q,
        G_mul_of_row_ite r' r (-s) hr' (G * G) q,
        G_mul_of_row_ite r r' s hr G q]
    ring
  rw [CPhysUnit557ModeBlockCompression275.lambda_rr, hG2, hG4]
  linear_combination -(1 / 12 * s * G r' q) * hss

private theorem lambda_ir_of_pair (r r' : Fin 24) (s : ℝ) (hss : s * s = 1)
    (hr : ∀ k : Fin 24, G r k = if k = r' then s else 0)
    (hr' : ∀ k : Fin 24, G r' k = if k = r then -s else 0)
    (q : Fin 24) :
    Λ (Fin.natAdd 24 r) (Fin.castAdd 24 q) = if q = r' then -s else 0 := by
  change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM (Fin.natAdd 24 r) (Fin.castAdd 24 q) = _
  have hG3 : ((G * G) * G) r q = -(s * s * G r q) := by
    rw [Matrix.mul_assoc, G_mul_of_row_ite r r' s hr (G * G) q,
        G_mul_of_row_ite r' r (-s) hr' G q]
    ring
  have hcomb : -((7 : ℝ) / 6 * G r q + 1 / 6 * ((G * G) * G) r q) = -G r q := by
    rw [hG3]
    linear_combination (1 / 6 * G r q) * hss
  rw [CPhysUnit557ModeBlockCompression275.lambda_ir, hcomb, hr q]
  by_cases hq : q = r' <;> simp [hq]

private theorem lambda_9_castAdd (q : Fin 24) :
    Λ 9 (Fin.castAdd 24 q) = if (9 : Fin 24) = q then 1 else 0 :=
  lambda_rr_of_pair 9 18 (-1) (by ring) G_row9 (by intro k; simpa using G_row18 k) q

private theorem lambda_14_castAdd (q : Fin 24) :
    Λ 14 (Fin.castAdd 24 q) = if (14 : Fin 24) = q then 1 else 0 :=
  lambda_rr_of_pair 14 13 1 (by ring) G_row14 G_row13 q

private theorem lambda_16_castAdd (q : Fin 24) :
    Λ 16 (Fin.castAdd 24 q) = if (16 : Fin 24) = q then 1 else 0 :=
  lambda_rr_of_pair 16 17 (-1) (by ring) G_row16 (by intro k; simpa using G_row17 k) q

private theorem lambda_37_castAdd (q : Fin 24) :
    Λ 37 (Fin.castAdd 24 q) = if q = 14 then -(-1 : ℝ) else 0 :=
  lambda_ir_of_pair 13 14 (-1) (by ring) G_row13 (by intro k; simpa using G_row14 k) q

private theorem lambda_41_castAdd (q : Fin 24) :
    Λ 41 (Fin.castAdd 24 q) = if q = 16 then -(1 : ℝ) else 0 :=
  lambda_ir_of_pair 17 16 1 (by ring) G_row17 G_row16 q

private theorem lambda_42_castAdd (q : Fin 24) :
    Λ 42 (Fin.castAdd 24 q) = if q = 9 then -(1 : ℝ) else 0 :=
  lambda_ir_of_pair 18 9 1 (by ring) G_row18 G_row9 q

private theorem A48_mul_lambda_27_castAdd (raw : Fin 8 → List (List (List ℚ))) (z : ℝ) (q : Fin 24) :
    (A48With raw z * Λ) 27 (Fin.castAdd 24 q) =
      A48With raw z 27 0 * (if (0 : Fin 24) = q then 1 else 0) +
      A48With raw z 27 9 * (if (9 : Fin 24) = q then 1 else 0) +
      A48With raw z 27 14 * (if (14 : Fin 24) = q then 1 else 0) +
      A48With raw z 27 16 * (if (16 : Fin 24) = q then 1 else 0) +
      A48With raw z 27 37 * (if q = 14 then -(-1 : ℝ) else 0) +
      A48With raw z 27 41 * (if q = 16 then -(1 : ℝ) else 0) +
      A48With raw z 27 42 * (if q = 9 then -(1 : ℝ) else 0) := by
  rw [A48_mul_row27 raw z Λ (Fin.castAdd 24 q),
      show Λ 0 (Fin.castAdd 24 q) = _ from lambda_0_castAdd q,
      show Λ 9 (Fin.castAdd 24 q) = _ from lambda_9_castAdd q,
      show Λ 14 (Fin.castAdd 24 q) = _ from lambda_14_castAdd q,
      show Λ 16 (Fin.castAdd 24 q) = _ from lambda_16_castAdd q,
      show Λ 27 (Fin.castAdd 24 q) = 0 from lambda_27_castAdd q,
      show Λ 37 (Fin.castAdd 24 q) = _ from lambda_37_castAdd q,
      show Λ 41 (Fin.castAdd 24 q) = _ from lambda_41_castAdd q,
      show Λ 42 (Fin.castAdd 24 q) = _ from lambda_42_castAdd q]
  ring

private theorem Pc_27_castAdd (raw : Fin 8 → List (List (List ℚ))) (z : ℝ) (q : Fin 24) :
    PcWith raw z 27 (Fin.castAdd 24 q) =
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) *
        A48With raw z 27 (Fin.castAdd 24 q) +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) *
        B48With raw z 27 (Fin.castAdd 24 q) -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) *
        (A48With raw z 27 (Fin.castAdd 24 q) + (A48With raw z * Λ) 27 (Fin.castAdd 24 q)) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) *
        (A48With raw z * A48With raw z) 27 (Fin.castAdd 24 q) := by
  have h1 := rho_lift_ir (ZPN209.litN (2 * z) (b z)) 3 q
  have h2 := mode_square_row27 q
  have h3 := lambda_27_castAdd q
  have h4 := one_ir 3 q
  have h5 := rho_I_one_sub_I_Gc_mul_lift_L_row3 q
  have h6 := rho_lift_L_mul_lift_L_row3 q
  have h7 := lambda_mul_row27 (A48With raw z) (Fin.castAdd 24 q)
  dsimp only [PcWith]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h7]
  change (9 * d z ^ 20) *
      rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) (b z)))
        (Fin.natAdd 24 3) (Fin.castAdd 24 q) +
    (4 * α * z ^ 2 * k z ^ 2 * d z ^ 18) *
      ((CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM) (Fin.natAdd 24 3) (Fin.castAdd 24 q) +
        2 * Λ (Fin.natAdd 24 3) (Fin.castAdd 24 q) +
        (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (Fin.natAdd 24 3) (Fin.castAdd 24 q)) +
    ((α / 4 - δ) * k z ^ 2 * d z ^ 20) *
      (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (Fin.natAdd 24 3) (Fin.castAdd 24 q) +
    (48 * z ^ 2 * k z * d z ^ 20) *
      rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))
        (Fin.natAdd 24 3) (Fin.castAdd 24 q) -
    (144 * z ^ 2 * b z ^ 2 * d z ^ 20) *
      rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)
        (Fin.natAdd 24 3) (Fin.castAdd 24 q) +
    (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) *
      A48With raw z 27 (Fin.castAdd 24 q) +
    (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) *
      B48With raw z 27 (Fin.castAdd 24 q) -
    (16 * z ^ 4 * k z ^ 2 * d z ^ 9) *
      (A48With raw z 27 (Fin.castAdd 24 q) + (A48With raw z * Λ) 27 (Fin.castAdd 24 q)) -
    (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) *
      (A48With raw z * A48With raw z) 27 (Fin.castAdd 24 q) = _
  rw [h1, h2, h3, h4, h5, h6]
  ring


private theorem entry_27_0 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    Dense03.Q z 27 0 = PcWith raw z 27 0 := by
  have hPc : PcWith raw z 27 0 =
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * A48With raw z 27 0 +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * B48With raw z 27 0 -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * (A48With raw z 27 0 + (A48With raw z * Λ) 27 0) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * (A48With raw z * A48With raw z) 27 0 :=
    Pc_27_castAdd raw z 0
  have hLam : (A48With raw z * Λ) 27 0 =
      A48With raw z 27 0 * (if (0 : Fin 24) = 0 then 1 else 0) +
      A48With raw z 27 9 * (if (9 : Fin 24) = 0 then 1 else 0) +
      A48With raw z 27 14 * (if (14 : Fin 24) = 0 then 1 else 0) +
      A48With raw z 27 16 * (if (16 : Fin 24) = 0 then 1 else 0) +
      A48With raw z 27 37 * (if (0 : Fin 24) = 14 then -(-1 : ℝ) else 0) +
      A48With raw z 27 41 * (if (0 : Fin 24) = 16 then -(1 : ℝ) else 0) +
      A48With raw z 27 42 * (if (0 : Fin 24) = 9 then -(1 : ℝ) else 0) :=
    A48_mul_lambda_27_castAdd raw z 0
  rw [Dense03.table_value_27_0 z]
  dsimp [Dense03.qp27_0, B557.pev, List.foldr]
  rw [hPc, hLam, A48_mul_row27 raw z (A48With raw z) 0,
      A48_27_0 raw hraw0 z, A48_0_0 raw hraw0 z, A48_27_9 raw hraw0 z, A48_9_0 raw hraw0 z, A48_27_14 raw hraw0 z, A48_14_0 raw hraw0 z, A48_27_16 raw hraw0 z, A48_16_0 raw hraw0 z, A48_27_27 raw hraw0 z, A48_27_37 raw hraw0 z, A48_37_0 raw hraw0 z, A48_27_41 raw hraw0 z, A48_41_0 raw hraw0 z, A48_27_42 raw hraw0 z, A48_42_0 raw hraw0 z, B48_27_0 raw hraw0 z]
  dsimp only [d, b, k, e, α]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

private theorem entry_27_9 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    Dense03.Q z 27 9 = PcWith raw z 27 9 := by
  have hPc : PcWith raw z 27 9 =
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * A48With raw z 27 9 +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * B48With raw z 27 9 -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * (A48With raw z 27 9 + (A48With raw z * Λ) 27 9) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * (A48With raw z * A48With raw z) 27 9 :=
    Pc_27_castAdd raw z 9
  have hLam : (A48With raw z * Λ) 27 9 =
      A48With raw z 27 0 * (if (0 : Fin 24) = 9 then 1 else 0) +
      A48With raw z 27 9 * (if (9 : Fin 24) = 9 then 1 else 0) +
      A48With raw z 27 14 * (if (14 : Fin 24) = 9 then 1 else 0) +
      A48With raw z 27 16 * (if (16 : Fin 24) = 9 then 1 else 0) +
      A48With raw z 27 37 * (if (9 : Fin 24) = 14 then -(-1 : ℝ) else 0) +
      A48With raw z 27 41 * (if (9 : Fin 24) = 16 then -(1 : ℝ) else 0) +
      A48With raw z 27 42 * (if (9 : Fin 24) = 9 then -(1 : ℝ) else 0) :=
    A48_mul_lambda_27_castAdd raw z 9
  rw [Dense03.table_value_27_9 z]
  dsimp [Dense03.qp27_9, B557.pev, List.foldr]
  rw [hPc, hLam, A48_mul_row27 raw z (A48With raw z) 9,
      A48_27_0 raw hraw0 z, A48_0_9 raw hraw0 z, A48_27_9 raw hraw0 z, A48_9_9 raw hraw0 z, A48_27_14 raw hraw0 z, A48_14_9 raw hraw0 z, A48_27_16 raw hraw0 z, A48_16_9 raw hraw0 z, A48_27_27 raw hraw0 z, A48_27_37 raw hraw0 z, A48_37_9 raw hraw0 z, A48_27_41 raw hraw0 z, A48_41_9 raw hraw0 z, A48_27_42 raw hraw0 z, A48_42_9 raw hraw0 z, B48_27_9 raw hraw0 z]
  dsimp only [d, b, k, e, α]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

private theorem entry_27_14 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    Dense03.Q z 27 14 = PcWith raw z 27 14 := by
  have hPc : PcWith raw z 27 14 =
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * A48With raw z 27 14 +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * B48With raw z 27 14 -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * (A48With raw z 27 14 + (A48With raw z * Λ) 27 14) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * (A48With raw z * A48With raw z) 27 14 :=
    Pc_27_castAdd raw z 14
  have hLam : (A48With raw z * Λ) 27 14 =
      A48With raw z 27 0 * (if (0 : Fin 24) = 14 then 1 else 0) +
      A48With raw z 27 9 * (if (9 : Fin 24) = 14 then 1 else 0) +
      A48With raw z 27 14 * (if (14 : Fin 24) = 14 then 1 else 0) +
      A48With raw z 27 16 * (if (16 : Fin 24) = 14 then 1 else 0) +
      A48With raw z 27 37 * (if (14 : Fin 24) = 14 then -(-1 : ℝ) else 0) +
      A48With raw z 27 41 * (if (14 : Fin 24) = 16 then -(1 : ℝ) else 0) +
      A48With raw z 27 42 * (if (14 : Fin 24) = 9 then -(1 : ℝ) else 0) :=
    A48_mul_lambda_27_castAdd raw z 14
  rw [Dense03.table_value_27_14 z]
  dsimp [Dense03.qp27_14, B557.pev, List.foldr]
  rw [hPc, hLam, A48_mul_row27 raw z (A48With raw z) 14,
      A48_27_0 raw hraw0 z, A48_0_14 raw hraw0 z, A48_27_9 raw hraw0 z, A48_9_14 raw hraw0 z, A48_27_14 raw hraw0 z, A48_14_14 raw hraw0 z, A48_27_16 raw hraw0 z, A48_16_14 raw hraw0 z, A48_27_27 raw hraw0 z, A48_27_37 raw hraw0 z, A48_37_14 raw hraw0 z, A48_27_41 raw hraw0 z, A48_41_14 raw hraw0 z, A48_27_42 raw hraw0 z, A48_42_14 raw hraw0 z, B48_27_14 raw hraw0 z]
  dsimp only [d, b, k, e, α]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

private theorem entry_27_16 (raw : Fin 8 → List (List (List ℚ))) (hraw0 : raw 0 = raw0) (z : ℝ) :
    Dense03.Q z 27 16 = PcWith raw z 27 16 := by
  have hPc : PcWith raw z 27 16 =
      (4 * z ^ 2 * k z ^ 2 * d z ^ 9 * (2 * d z ^ 2 - 16 * z ^ 2)) * A48With raw z 27 16 +
      (8 * z ^ 3 * b z ^ 2 * k z ^ 2 * d z ^ 8) * B48With raw z 27 16 -
      (16 * z ^ 4 * k z ^ 2 * d z ^ 9) * (A48With raw z 27 16 + (A48With raw z * Λ) 27 16) -
      (16 * z ^ 4 * b z ^ 2 * k z ^ 2 / α) * (A48With raw z * A48With raw z) 27 16 :=
    Pc_27_castAdd raw z 16
  have hLam : (A48With raw z * Λ) 27 16 =
      A48With raw z 27 0 * (if (0 : Fin 24) = 16 then 1 else 0) +
      A48With raw z 27 9 * (if (9 : Fin 24) = 16 then 1 else 0) +
      A48With raw z 27 14 * (if (14 : Fin 24) = 16 then 1 else 0) +
      A48With raw z 27 16 * (if (16 : Fin 24) = 16 then 1 else 0) +
      A48With raw z 27 37 * (if (16 : Fin 24) = 14 then -(-1 : ℝ) else 0) +
      A48With raw z 27 41 * (if (16 : Fin 24) = 16 then -(1 : ℝ) else 0) +
      A48With raw z 27 42 * (if (16 : Fin 24) = 9 then -(1 : ℝ) else 0) :=
    A48_mul_lambda_27_castAdd raw z 16
  rw [Dense03.table_value_27_16 z]
  dsimp [Dense03.qp27_16, B557.pev, List.foldr]
  rw [hPc, hLam, A48_mul_row27 raw z (A48With raw z) 16,
      A48_27_0 raw hraw0 z, A48_0_16 raw hraw0 z, A48_27_9 raw hraw0 z, A48_9_16 raw hraw0 z, A48_27_14 raw hraw0 z, A48_14_16 raw hraw0 z, A48_27_16 raw hraw0 z, A48_16_16 raw hraw0 z, A48_27_27 raw hraw0 z, A48_27_37 raw hraw0 z, A48_37_16 raw hraw0 z, A48_27_41 raw hraw0 z, A48_41_16 raw hraw0 z, A48_27_42 raw hraw0 z, A48_42_16 raw hraw0 z, B48_27_16 raw hraw0 z]
  dsimp only [d, b, k, e, α]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

theorem literal_unit557_row_03_ir
    (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 27)
    (hj : j.val ∈ ([0, 9, 14, 16] : List ℕ)) :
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
  intro idx_let raw_let Cj_let α_let δ_let Λ_let Gc_let rho_let d_let b_let k_let e_let A48_let B48_let Pclear_let idx2_let tab_let den_let Q_let _hgroup
  change Dense03.Q z i j = PcWith raw_let z i j
  have hraw0 : raw_let 0 = raw0 := rfl
  have hi27 : i = 27 := Fin.ext hi
  subst hi27
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with hj0 | hj9 | hj14 | hj16
  · have hj' : j = 0 := Fin.ext hj0
    subst hj'
    exact entry_27_0 raw_let hraw0 z
  · have hj' : j = 9 := Fin.ext hj9
    subst hj'
    exact entry_27_9 raw_let hraw0 z
  · have hj' : j = 14 := Fin.ext hj14
    subst hj'
    exact entry_27_14 raw_let hraw0 z
  · have hj' : j = 16 := Fin.ext hj16
    subst hj'
    exact entry_27_16 raw_let hraw0 z
end CPhysUnit557Row03IRPolynomial309
