import CPhysUnit557DenseRows02QSide275
import CPhysLow074Mode2Rows02_03Clearing240
import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557ModeBlockCompression275
import Cert557
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557Row02IIPolynomial307

noncomputable def idxL : Fin 8 → List ℕ := CPhysUnit557DenseRows02QSide275.idxL

noncomputable def raw1L : List (List (List ℚ)) :=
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
    ]

noncomputable def c1Val (l : Fin 8) (p q : ℕ) : ℝ :=
  ((((raw1L.getD l.val []).getD p []).getD q 0 : ℚ) : ℝ)

noncomputable def a1Val (z : ℝ) (p q : ℕ) : ℝ :=
  let d : ℝ := 1 + z ^ 2
  let e : ℝ := 4 * z - d
  ∑ l : Fin 8, (e ^ l.val * d ^ (7 - l.val)) * c1Val l p q

noncomputable def b1Val (z : ℝ) (p q : ℕ) : ℝ :=
  let d : ℝ := 1 + z ^ 2
  let e : ℝ := 4 * z - d
  ∑ l : Fin 8, (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) * c1Val l p q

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

theorem Cj_of_eq_c1Val (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L)
    (k : Fin 8) (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 1) (hm : m.val ∈ idxL 1) :
    Cj_of raw k i m = c1Val k ((idxL 1).idxOf i.val) ((idxL 1).idxOf m.val) := by
  unfold Cj_of c1Val
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · rw [if_pos ⟨hi, hm⟩, hraw1]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨hib, _⟩
    exact CPhysUnit557DenseRows02QSide275.idx_disjoint b 1 hb _ hib hi
  · intro h
    exact absurd (Finset.mem_univ (1 : Fin 8)) h

theorem Cj_of_eq_zero (raw : Fin 8 → List (List (List ℚ)))
    (k : Fin 8) (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 1) (hm : m.val ∉ idxL 1) :
    Cj_of raw k i m = 0 := by
  unfold Cj_of
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · rw [if_neg (fun h => hm h.2)]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨hib, _⟩
    exact CPhysUnit557DenseRows02QSide275.idx_disjoint b 1 hb _ hib hi
  · intro h
    exact absurd (Finset.mem_univ (1 : Fin 8)) h

theorem A48_of_eq_a1Val (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L)
    (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 1) (hm : m.val ∈ idxL 1) :
    A48_of z raw i m = a1Val z ((idxL 1).idxOf i.val) ((idxL 1).idxOf m.val) := by
  simp only [A48_of, a1Val, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Cj_of_eq_c1Val raw hraw1 l i m hi hm]

theorem A48_of_eq_zero (z : ℝ) (raw : Fin 8 → List (List (List ℚ)))
    (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 1) (hm : m.val ∉ idxL 1) :
    A48_of z raw i m = 0 := by
  simp only [A48_of, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [Cj_of_eq_zero raw l i m hi hm, mul_zero]

theorem B48_of_eq_b1Val (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L)
    (i m : Fin (24 + 24)) (hi : i.val ∈ idxL 1) (hm : m.val ∈ idxL 1) :
    B48_of z raw i m = b1Val z ((idxL 1).idxOf i.val) ((idxL 1).idxOf m.val) := by
  simp only [B48_of, b1Val, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Cj_of_eq_c1Val raw hraw1 l i m hi hm]

theorem mem_idxL1_iff (m : Fin (24 + 24)) :
    m.val ∈ idxL 1 ↔
      m = Fin.castAdd 24 1 ∨ m = Fin.castAdd 24 5 ∨ m = Fin.castAdd 24 10 ∨
      m = Fin.castAdd 24 15 ∨ m = Fin.castAdd 24 20 ∨ m = Fin.natAdd 24 2 ∨
      m = Fin.natAdd 24 4 ∨ m = Fin.natAdd 24 11 ∨ m = Fin.natAdd 24 12 ∨
      m = Fin.natAdd 24 19 := by
  revert m
  unfold idxL CPhysUnit557DenseRows02QSide275.idxL
  decide

theorem sum_idxL1 (f : Fin (24 + 24) → ℝ)
    (hf : ∀ m : Fin (24 + 24), m.val ∉ idxL 1 → f m = 0) :
    (∑ m : Fin (24 + 24), f m) =
      f (Fin.castAdd 24 1) + f (Fin.castAdd 24 5) + f (Fin.castAdd 24 10) +
      f (Fin.castAdd 24 15) + f (Fin.castAdd 24 20) + f (Fin.natAdd 24 2) +
      f (Fin.natAdd 24 4) + f (Fin.natAdd 24 11) + f (Fin.natAdd 24 12) +
      f (Fin.natAdd 24 19) := by
  have hsub : (∑ m : Fin (24 + 24), f m) =
      ∑ m ∈ ({Fin.castAdd 24 1, Fin.castAdd 24 5, Fin.castAdd 24 10,
              Fin.castAdd 24 15, Fin.castAdd 24 20, Fin.natAdd 24 2,
              Fin.natAdd 24 4, Fin.natAdd 24 11, Fin.natAdd 24 12,
              Fin.natAdd 24 19} : Finset (Fin (24 + 24))), f m := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun m _ hm => hf m ?_)
    intro hm1
    apply hm
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact (mem_idxL1_iff m).mp hm1
  rw [hsub]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

theorem row26_mem_idxL1 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 :=
  CPhysUnit557DenseRows02QSide275.owned_rows_groups.2.1

theorem row26_idxOf_idxL1 : (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 :=
  CPhysUnit557DenseRows02QSide275.owned_rows_groups.2.2

theorem A48_of_mul_row26 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L)
    (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (j : Fin (24 + 24)) :
    (A48_of z raw * M) (Fin.natAdd 24 2) j =
      a1Val z 5 0 * M (Fin.castAdd 24 1) j +
      a1Val z 5 1 * M (Fin.castAdd 24 5) j +
      a1Val z 5 2 * M (Fin.castAdd 24 10) j +
      a1Val z 5 3 * M (Fin.castAdd 24 15) j +
      a1Val z 5 4 * M (Fin.castAdd 24 20) j +
      a1Val z 5 5 * M (Fin.natAdd 24 2) j +
      a1Val z 5 6 * M (Fin.natAdd 24 4) j +
      a1Val z 5 7 * M (Fin.natAdd 24 11) j +
      a1Val z 5 8 * M (Fin.natAdd 24 12) j +
      a1Val z 5 9 * M (Fin.natAdd 24 19) j := by
  rw [Matrix.mul_apply, sum_idxL1]
  · have h0 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have h1 : (Fin.castAdd 24 (5 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (5 : Fin 24)).val = 1 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have h2 : (Fin.castAdd 24 (10 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (10 : Fin 24)).val = 2 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have h3 : (Fin.castAdd 24 (15 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (15 : Fin 24)).val = 3 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have h4 : (Fin.castAdd 24 (20 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (20 : Fin 24)).val = 4 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have h5 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 := ⟨row26_mem_idxL1, row26_idxOf_idxL1⟩
    have h6 : (Fin.natAdd 24 (4 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val = 6 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have h7 : (Fin.natAdd 24 (11 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val = 7 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have h8 : (Fin.natAdd 24 (12 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val = 8 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have h9 : (Fin.natAdd 24 (19 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val = 9 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    rw [A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h0.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h1.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h2.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h3.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h4.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h5.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h6.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h7.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h8.1,
        A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 h9.1,
        row26_idxOf_idxL1, h0.2, h1.2, h2.2, h3.2, h4.2, h6.2, h7.2, h8.2, h9.2]
  · intro m hm
    rw [A48_of_eq_zero z raw (Fin.natAdd 24 2) m row26_mem_idxL1 hm, zero_mul]

theorem vec8_2 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0, a1, a2, a3, a4, a5, a6, a7] (2 : Fin 8) = a2 := rfl
theorem vec8_3 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0, a1, a2, a3, a4, a5, a6, a7] (3 : Fin 8) = a3 := rfl
theorem vec8_4 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0, a1, a2, a3, a4, a5, a6, a7] (4 : Fin 8) = a4 := rfl
theorem vec8_5 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0, a1, a2, a3, a4, a5, a6, a7] (5 : Fin 8) = a5 := rfl
theorem vec8_6 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0, a1, a2, a3, a4, a5, a6, a7] (6 : Fin 8) = a6 := rfl
theorem vec8_7 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) :
    ![a0, a1, a2, a3, a4, a5, a6, a7] (7 : Fin 8) = a7 := rfl
theorem vec3_2 {α : Type*} (a0 a1 a2 : α) :
    ![a0, a1, a2] (2 : Fin 3) = a2 := rfl

theorem G_row_4 (k : Fin 24) : KWCPhys363.G 4 k = if k = 5 then (-1 : ℝ) else 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.j,
      KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1,
      CPhysLow074Mode2Rows02_03Clearing240.R03.sm_mul,
      KWCPhys363.signedMatrix, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec3_2,
      Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_5 (k : Fin 24) : KWCPhys363.G 5 k = if k = 4 then (1 : ℝ) else 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.j,
      KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1,
      CPhysLow074Mode2Rows02_03Clearing240.R03.sm_mul,
      KWCPhys363.signedMatrix, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec3_2,
      Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_10 (k : Fin 24) :
    KWCPhys363.G 10 k = (if k = 11 then (-1 : ℝ) else 0) + (if k = 19 then (-1 : ℝ) else 0) := by
  fin_cases k <;>
    norm_num [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.j,
      KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1,
      CPhysLow074Mode2Rows02_03Clearing240.R03.sm_mul,
      KWCPhys363.signedMatrix, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec3_2,
      Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_11 (k : Fin 24) :
    KWCPhys363.G 11 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;>
    norm_num [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.j,
      KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1,
      CPhysLow074Mode2Rows02_03Clearing240.R03.sm_mul,
      KWCPhys363.signedMatrix, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec3_2,
      Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_12 (k : Fin 24) : KWCPhys363.G 12 k = 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.j,
      KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1,
      CPhysLow074Mode2Rows02_03Clearing240.R03.sm_mul,
      KWCPhys363.signedMatrix, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec3_2,
      Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_15 (k : Fin 24) : KWCPhys363.G 15 k = 0 := by
  fin_cases k <;>
    norm_num [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.j,
      KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1,
      CPhysLow074Mode2Rows02_03Clearing240.R03.sm_mul,
      KWCPhys363.signedMatrix, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec3_2,
      Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_19 (k : Fin 24) :
    KWCPhys363.G 19 k = (if k = 10 then (1 : ℝ) else 0) + (if k = 20 then (-1 : ℝ) else 0) := by
  fin_cases k <;>
    norm_num [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.j,
      KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1,
      CPhysLow074Mode2Rows02_03Clearing240.R03.sm_mul,
      KWCPhys363.signedMatrix, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec3_2,
      Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G_row_20 (k : Fin 24) :
    KWCPhys363.G 20 k = (if k = 11 then (1 : ℝ) else 0) + (if k = 19 then (1 : ℝ) else 0) := by
  fin_cases k <;>
    norm_num [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.j,
      KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1,
      CPhysLow074Mode2Rows02_03Clearing240.R03.sm_mul,
      KWCPhys363.signedMatrix, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT,
      vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, vec3_2,
      Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem G2_row_1 (k : Fin 24) : (KWCPhys363.G * KWCPhys363.G) 1 k = if k = 1 then (-1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_P,
    CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_R,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G3_row_1 (k : Fin 24) : ((KWCPhys363.G * KWCPhys363.G) * KWCPhys363.G) 1 k = if k = 2 then (1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [G2_row_1, CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_P,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G2_row_2 (k : Fin 24) : (KWCPhys363.G * KWCPhys363.G) 2 k = if k = 2 then (-1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_R,
    CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_P,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G3_row_2 (k : Fin 24) : ((KWCPhys363.G * KWCPhys363.G) * KWCPhys363.G) 2 k = if k = 1 then (-1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [G2_row_2, CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_R,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G4_row_2 (k : Fin 24) : ((KWCPhys363.G * KWCPhys363.G) * (KWCPhys363.G * KWCPhys363.G)) 2 k = if k = 2 then (1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [G2_row_2, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G2_row_4 (k : Fin 24) : (KWCPhys363.G * KWCPhys363.G) 4 k = if k = 4 then (-1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_4, G_row_5, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G4_row_4 (k : Fin 24) : ((KWCPhys363.G * KWCPhys363.G) * (KWCPhys363.G * KWCPhys363.G)) 4 k = if k = 4 then (1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [G2_row_4, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G2_row_5 (k : Fin 24) : (KWCPhys363.G * KWCPhys363.G) 5 k = if k = 5 then (-1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_5, G_row_4, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G3_row_5 (k : Fin 24) : ((KWCPhys363.G * KWCPhys363.G) * KWCPhys363.G) 5 k = if k = 4 then (-1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [G2_row_5, G_row_5, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

theorem G2_row_10 (k : Fin 24) :
    (KWCPhys363.G * KWCPhys363.G) 10 k = (if k = 10 then (-2 : ℝ) else 0) + (if k = 20 then (2 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_10, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, G_row_11, G_row_19]
  split_ifs <;> ring

theorem G3_row_10 (k : Fin 24) :
    ((KWCPhys363.G * KWCPhys363.G) * KWCPhys363.G) 10 k = (if k = 11 then (4 : ℝ) else 0) + (if k = 19 then (4 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G2_row_10, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, G_row_10, G_row_20]
  split_ifs <;> ring

theorem G2_row_11 (k : Fin 24) :
    (KWCPhys363.G * KWCPhys363.G) 11 k = (if k = 11 then (-2 : ℝ) else 0) + (if k = 19 then (-2 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_11, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, G_row_10, G_row_20]
  split_ifs <;> ring

theorem G2_row_19 (k : Fin 24) :
    (KWCPhys363.G * KWCPhys363.G) 19 k = (if k = 11 then (-2 : ℝ) else 0) + (if k = 19 then (-2 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_19, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, G_row_10, G_row_20]
  split_ifs <;> ring

theorem G4_row_11 (k : Fin 24) :
    ((KWCPhys363.G * KWCPhys363.G) * (KWCPhys363.G * KWCPhys363.G)) 11 k = (if k = 11 then (8 : ℝ) else 0) + (if k = 19 then (8 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G2_row_11, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, G2_row_19]
  split_ifs <;> ring

theorem G4_row_19 (k : Fin 24) :
    ((KWCPhys363.G * KWCPhys363.G) * (KWCPhys363.G * KWCPhys363.G)) 19 k = (if k = 11 then (8 : ℝ) else 0) + (if k = 19 then (8 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G2_row_19, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, G2_row_11]
  split_ifs <;> ring

theorem G2_row_12 (k : Fin 24) : (KWCPhys363.G * KWCPhys363.G) 12 k = 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_12, zero_mul, Finset.sum_const_zero]

theorem G4_row_12 (k : Fin 24) : ((KWCPhys363.G * KWCPhys363.G) * (KWCPhys363.G * KWCPhys363.G)) 12 k = 0 := by
  rw [Matrix.mul_apply]
  simp only [G2_row_12, zero_mul, Finset.sum_const_zero]

theorem G2_row_15 (k : Fin 24) : (KWCPhys363.G * KWCPhys363.G) 15 k = 0 := by
  rw [Matrix.mul_apply]
  simp only [G_row_15, zero_mul, Finset.sum_const_zero]

theorem G3_row_15 (k : Fin 24) : ((KWCPhys363.G * KWCPhys363.G) * KWCPhys363.G) 15 k = 0 := by
  rw [Matrix.mul_apply]
  simp only [G2_row_15, zero_mul, Finset.sum_const_zero]

theorem G2_row_20 (k : Fin 24) :
    (KWCPhys363.G * KWCPhys363.G) 20 k = (if k = 10 then (2 : ℝ) else 0) + (if k = 20 then (-2 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G_row_20, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, G_row_11, G_row_19]
  split_ifs <;> ring

theorem G3_row_20 (k : Fin 24) :
    ((KWCPhys363.G * KWCPhys363.G) * KWCPhys363.G) 20 k = (if k = 11 then (-4 : ℝ) else 0) + (if k = 19 then (-4 : ℝ) else 0) := by
  rw [Matrix.mul_apply]
  simp only [G2_row_20, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, G_row_10, G_row_20]
  split_ifs <;> ring

theorem Lambda_row_26 (m : Fin (24 + 24)) :
    ΛL (Fin.natAdd 24 2) m =
      (if m = Fin.natAdd 24 2 then (1 : ℝ) else 0) +
      (if m = Fin.castAdd 24 1 then (-1 : ℝ) else 0) := by
  cases m using Fin.addCases with
  | left c =>
    have h1 : Fin.castAdd 24 c ≠ Fin.natAdd 24 (2 : Fin 24) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [if_neg h1, zero_add]
    unfold ΛL
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir,
        CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_R, G3_row_2]
    rcases eq_or_ne c 1 with rfl | hc
    · norm_num
    · simp only [Fin.castAdd_inj, hc, if_false]; ring
  | right c =>
    have h2 : Fin.natAdd 24 c ≠ Fin.castAdd 24 (1 : Fin 24) := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [if_neg h2, add_zero]
    unfold ΛL
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii, G2_row_2, G4_row_2]
    rcases eq_or_ne c 2 with rfl | hc
    · norm_num
    · simp only [Fin.natAdd_inj, hc, Ne.symm hc, if_false]; ring

theorem Lambda_ii_2 (c : Fin 24) :
    ΛL (Fin.natAdd 24 2) (Fin.natAdd 24 c) = if c = 2 then (1 : ℝ) else 0 := by
  rw [Lambda_row_26 (Fin.natAdd 24 c)]
  have h2 : Fin.natAdd 24 c ≠ Fin.castAdd 24 (1 : Fin 24) := by
    intro h; have := congrArg Fin.val h; simp at this
  rw [if_neg h2, add_zero]
  simp only [Fin.natAdd_inj]

theorem Lambda_mul_row26 (M : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) (j : Fin (24 + 24)) :
    (ΛL * M) (Fin.natAdd 24 2) j = M (Fin.natAdd 24 2) j - M (Fin.castAdd 24 1) j := by
  simp only [Matrix.mul_apply, Lambda_row_26, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem rhoL_ii (A : Matrix (Fin 24) (Fin 24) ℂ) (r c : Fin 24) :
    rhoL A (Fin.natAdd 24 r) (Fin.natAdd 24 c) = (A r c).re := by
  simp only [rhoL, Fin.addCases_right]

theorem lift_re (A : Matrix (Fin 24) (Fin 24) ℝ) (r c : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift A r c).re = A r c := by
  simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re]

theorem ofReal_ite_one (x a : Fin 24) :
    (((if x = a then (1 : ℝ) else 0) : ℝ) : ℂ) = if x = a then (1 : ℂ) else 0 := by
  split_ifs <;> simp

theorem rhoL_litN (z b : ℝ) (c : Fin 24) :
    rhoL (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b))
      (Fin.natAdd 24 2) (Fin.natAdd 24 c) =
      (b ^ 4 * 2 + b ^ 2 * (2 * z) ^ 2 * 8 + (2 * z) ^ 4 * 16) * (if c = 2 then (1 : ℝ) else 0) +
      (b * (2 * z) ^ 3) * ((if c = 12 then (16 / 3 : ℝ) else 0) + (if c = 19 then (32 / 3 : ℝ) else 0)) +
      (2 * z) ^ 4 * (if c = 4 then (32 / 3 : ℝ) else 0) := by
  rw [rhoL_ii, lift_re, CPhysLow074Mode2Rows02_03Clearing240.R02.litN_row]

theorem rhoL_term4 (c : Fin 24) :
    rhoL (Complex.I • (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcL) *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L)) (Fin.natAdd 24 2) (Fin.natAdd 24 c) =
      if c = 2 then (-1 : ℝ) else 0 := by
  rw [rhoL_ii]
  have hmul : (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcL) *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L) 2 c =
      (KWCPhys363.L 2 c : ℂ) - Complex.I * (KWCPhys363.L 1 c : ℂ) := by
    rw [Matrix.mul_apply]
    simp only [GcL, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_R, sub_mul,
      ofReal_ite_one, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.smul_apply, smul_eq_mul, hmul,
      CPhysLow074Mode2Rows02_03Clearing240.R02.L_row_R,
      CPhysLow074Mode2Rows02_03Clearing240.R02.L_row_P]
  rcases eq_or_ne c 2 with rfl | hc2
  · norm_num
  · rcases eq_or_ne c 1 with rfl | hc1
    · norm_num
    · simp [hc2, hc1]

theorem rhoL_term5 (c : Fin 24) :
    rhoL (CPhysOutputHermitianSymmetries134.lift KWCPhys363.L *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L) (Fin.natAdd 24 2) (Fin.natAdd 24 c) =
      if c = 2 then (-1 : ℝ) else 0 := by
  rw [rhoL_ii]
  have hmul : (CPhysOutputHermitianSymmetries134.lift KWCPhys363.L *
      CPhysOutputHermitianSymmetries134.lift KWCPhys363.L) 2 c = (KWCPhys363.L 1 c : ℂ) := by
    rw [Matrix.mul_apply]
    simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      CPhysLow074Mode2Rows02_03Clearing240.R02.L_row_R,
      ofReal_ite_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hmul, Complex.ofReal_re, CPhysLow074Mode2Rows02_03Clearing240.R02.L_row_P]

theorem A48_Lambda_row26_2 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    (A48_of z raw * ΛL) (Fin.natAdd 24 2) (Fin.natAdd 24 2) = -a1Val z 5 0 + a1Val z 5 5 := by
  rw [A48_of_mul_row26 z raw hraw1 ΛL (Fin.natAdd 24 2)]
  unfold ΛL
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri 1 2,
      CPhysUnit557ModeBlockCompression275.lambda_ri 5 2,
      CPhysUnit557ModeBlockCompression275.lambda_ri 10 2,
      CPhysUnit557ModeBlockCompression275.lambda_ri 15 2,
      CPhysUnit557ModeBlockCompression275.lambda_ri 20 2,
      CPhysUnit557ModeBlockCompression275.lambda_ii 2 2,
      CPhysUnit557ModeBlockCompression275.lambda_ii 4 2,
      CPhysUnit557ModeBlockCompression275.lambda_ii 11 2,
      CPhysUnit557ModeBlockCompression275.lambda_ii 12 2,
      CPhysUnit557ModeBlockCompression275.lambda_ii 19 2,
      CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_P, G3_row_1,
      G_row_5, G3_row_5,
      G_row_10, G3_row_10,
      G_row_15, G3_row_15,
      G_row_20, G3_row_20,
      G2_row_2, G4_row_2,
      G2_row_4, G4_row_4,
      G2_row_11, G4_row_11,
      G2_row_12, G4_row_12,
      G2_row_19, G4_row_19]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem A48_Lambda_row26_4 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    (A48_of z raw * ΛL) (Fin.natAdd 24 2) (Fin.natAdd 24 4) = a1Val z 5 1 + a1Val z 5 6 := by
  rw [A48_of_mul_row26 z raw hraw1 ΛL (Fin.natAdd 24 4)]
  unfold ΛL
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri 1 4,
      CPhysUnit557ModeBlockCompression275.lambda_ri 5 4,
      CPhysUnit557ModeBlockCompression275.lambda_ri 10 4,
      CPhysUnit557ModeBlockCompression275.lambda_ri 15 4,
      CPhysUnit557ModeBlockCompression275.lambda_ri 20 4,
      CPhysUnit557ModeBlockCompression275.lambda_ii 2 4,
      CPhysUnit557ModeBlockCompression275.lambda_ii 4 4,
      CPhysUnit557ModeBlockCompression275.lambda_ii 11 4,
      CPhysUnit557ModeBlockCompression275.lambda_ii 12 4,
      CPhysUnit557ModeBlockCompression275.lambda_ii 19 4,
      CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_P, G3_row_1,
      G_row_5, G3_row_5,
      G_row_10, G3_row_10,
      G_row_15, G3_row_15,
      G_row_20, G3_row_20,
      G2_row_2, G4_row_2,
      G2_row_4, G4_row_4,
      G2_row_11, G4_row_11,
      G2_row_12, G4_row_12,
      G2_row_19, G4_row_19]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem A48_Lambda_row26_11 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    (A48_of z raw * ΛL) (Fin.natAdd 24 2) (Fin.natAdd 24 11) = (-1 / 2 : ℝ) * a1Val z 5 2 + (1 / 2 : ℝ) * a1Val z 5 4 + (3 / 2 : ℝ) * a1Val z 5 7 + (1 / 2 : ℝ) * a1Val z 5 9 := by
  rw [A48_of_mul_row26 z raw hraw1 ΛL (Fin.natAdd 24 11)]
  unfold ΛL
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri 1 11,
      CPhysUnit557ModeBlockCompression275.lambda_ri 5 11,
      CPhysUnit557ModeBlockCompression275.lambda_ri 10 11,
      CPhysUnit557ModeBlockCompression275.lambda_ri 15 11,
      CPhysUnit557ModeBlockCompression275.lambda_ri 20 11,
      CPhysUnit557ModeBlockCompression275.lambda_ii 2 11,
      CPhysUnit557ModeBlockCompression275.lambda_ii 4 11,
      CPhysUnit557ModeBlockCompression275.lambda_ii 11 11,
      CPhysUnit557ModeBlockCompression275.lambda_ii 12 11,
      CPhysUnit557ModeBlockCompression275.lambda_ii 19 11,
      CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_P, G3_row_1,
      G_row_5, G3_row_5,
      G_row_10, G3_row_10,
      G_row_15, G3_row_15,
      G_row_20, G3_row_20,
      G2_row_2, G4_row_2,
      G2_row_4, G4_row_4,
      G2_row_11, G4_row_11,
      G2_row_12, G4_row_12,
      G2_row_19, G4_row_19]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

theorem A48_Lambda_row26_12 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    (A48_of z raw * ΛL) (Fin.natAdd 24 2) (Fin.natAdd 24 12) = a1Val z 5 8 := by
  rw [A48_of_mul_row26 z raw hraw1 ΛL (Fin.natAdd 24 12)]
  unfold ΛL
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri 1 12,
      CPhysUnit557ModeBlockCompression275.lambda_ri 5 12,
      CPhysUnit557ModeBlockCompression275.lambda_ri 10 12,
      CPhysUnit557ModeBlockCompression275.lambda_ri 15 12,
      CPhysUnit557ModeBlockCompression275.lambda_ri 20 12,
      CPhysUnit557ModeBlockCompression275.lambda_ii 2 12,
      CPhysUnit557ModeBlockCompression275.lambda_ii 4 12,
      CPhysUnit557ModeBlockCompression275.lambda_ii 11 12,
      CPhysUnit557ModeBlockCompression275.lambda_ii 12 12,
      CPhysUnit557ModeBlockCompression275.lambda_ii 19 12,
      CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_P, G3_row_1,
      G_row_5, G3_row_5,
      G_row_10, G3_row_10,
      G_row_15, G3_row_15,
      G_row_20, G3_row_20,
      G2_row_2, G4_row_2,
      G2_row_4, G4_row_4,
      G2_row_11, G4_row_11,
      G2_row_12, G4_row_12,
      G2_row_19, G4_row_19]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem A48_Lambda_row26_19 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    (A48_of z raw * ΛL) (Fin.natAdd 24 2) (Fin.natAdd 24 19) = (-1 / 2 : ℝ) * a1Val z 5 2 + (1 / 2 : ℝ) * a1Val z 5 4 + (1 / 2 : ℝ) * a1Val z 5 7 + (3 / 2 : ℝ) * a1Val z 5 9 := by
  rw [A48_of_mul_row26 z raw hraw1 ΛL (Fin.natAdd 24 19)]
  unfold ΛL
  rw [CPhysUnit557ModeBlockCompression275.lambda_ri 1 19,
      CPhysUnit557ModeBlockCompression275.lambda_ri 5 19,
      CPhysUnit557ModeBlockCompression275.lambda_ri 10 19,
      CPhysUnit557ModeBlockCompression275.lambda_ri 15 19,
      CPhysUnit557ModeBlockCompression275.lambda_ri 20 19,
      CPhysUnit557ModeBlockCompression275.lambda_ii 2 19,
      CPhysUnit557ModeBlockCompression275.lambda_ii 4 19,
      CPhysUnit557ModeBlockCompression275.lambda_ii 11 19,
      CPhysUnit557ModeBlockCompression275.lambda_ii 12 19,
      CPhysUnit557ModeBlockCompression275.lambda_ii 19 19,
      CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_P, G3_row_1,
      G_row_5, G3_row_5,
      G_row_10, G3_row_10,
      G_row_15, G3_row_15,
      G_row_20, G3_row_20,
      G2_row_2, G4_row_2,
      G2_row_4, G4_row_4,
      G2_row_11, G4_row_11,
      G2_row_12, G4_row_12,
      G2_row_19, G4_row_19]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  ring

theorem a1Val_rep_0 (z : ℝ) : a1Val z 0 0 = (1523 / 1000000 : ℝ) + (3011 / 250000 : ℝ) * z + (-12171 / 1000000 : ℝ) * z ^ 2 + (13169 / 125000 : ℝ) * z ^ 3 + (-125953 / 1000000 : ℝ) * z ^ 4 + (90797 / 250000 : ℝ) * z ^ 5 + (-347303 / 1000000 : ℝ) * z ^ 6 + (34759 / 62500 : ℝ) * z ^ 7 + (-347303 / 1000000 : ℝ) * z ^ 8 + (90797 / 250000 : ℝ) * z ^ 9 + (-125953 / 1000000 : ℝ) * z ^ 10 + (13169 / 125000 : ℝ) * z ^ 11 + (-12171 / 1000000 : ℝ) * z ^ 12 + (3011 / 250000 : ℝ) * z ^ 13 + (1523 / 1000000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 0 []).getD 0 0 : ℚ) = (3493 / 1000000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 0 []).getD 0 0 : ℚ) = (19 / 15625 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 0 []).getD 0 0 : ℚ) = (-541 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 0 []).getD 0 0 : ℚ) = (79 / 500000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 0 []).getD 0 0 : ℚ) = (-41 / 1000000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 0 []).getD 0 0 : ℚ) = (1 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 0 []).getD 0 0 : ℚ) = (-3 / 1000000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 0 []).getD 0 0 : ℚ) = (1 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_1 (z : ℝ) : a1Val z 0 2 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 0 []).getD 2 0 : ℚ) = (-4141 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 0 []).getD 2 0 : ℚ) = (-3469 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 0 []).getD 2 0 : ℚ) = (303 / 200000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 0 []).getD 2 0 : ℚ) = (-7 / 15625 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 0 []).getD 2 0 : ℚ) = (59 / 500000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 0 []).getD 2 0 : ℚ) = (-3 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 0 []).getD 2 0 : ℚ) = (7 / 1000000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 0 []).getD 2 0 : ℚ) = (-1 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_2 (z : ℝ) : a1Val z 0 3 = (5721 / 1000000 : ℝ) + (9063 / 125000 : ℝ) * z + (-19277 / 200000 : ℝ) * z ^ 2 + (39349 / 62500 : ℝ) * z ^ 3 + (-803939 / 1000000 : ℝ) * z ^ 4 + (264329 / 125000 : ℝ) * z ^ 5 + (-2070069 / 1000000 : ℝ) * z ^ 6 + (19879 / 6250 : ℝ) * z ^ 7 + (-2070069 / 1000000 : ℝ) * z ^ 8 + (264329 / 125000 : ℝ) * z ^ 9 + (-803939 / 1000000 : ℝ) * z ^ 10 + (39349 / 62500 : ℝ) * z ^ 11 + (-19277 / 200000 : ℝ) * z ^ 12 + (9063 / 125000 : ℝ) * z ^ 13 + (5721 / 1000000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 0 []).getD 3 0 : ℚ) = (8809 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 0 []).getD 3 0 : ℚ) = (7391 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 0 []).getD 3 0 : ℚ) = (-3223 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 0 []).getD 3 0 : ℚ) = (19 / 20000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 0 []).getD 3 0 : ℚ) = (-1 / 4000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 0 []).getD 3 0 : ℚ) = (63 / 1000000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 0 []).getD 3 0 : ℚ) = (-1 / 62500 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 0 []).getD 3 0 : ℚ) = (1 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_3 (z : ℝ) : a1Val z 0 4 = (2693 / 1000000 : ℝ) + (8521 / 250000 : ℝ) * z + (-45373 / 1000000 : ℝ) * z ^ 2 + (37003 / 125000 : ℝ) * z ^ 3 + (-15119 / 40000 : ℝ) * z ^ 4 + (248519 / 250000 : ℝ) * z ^ 5 + (-38969 / 40000 : ℝ) * z ^ 6 + (18713 / 12500 : ℝ) * z ^ 7 + (-38969 / 40000 : ℝ) * z ^ 8 + (248519 / 250000 : ℝ) * z ^ 9 + (-15119 / 40000 : ℝ) * z ^ 10 + (37003 / 125000 : ℝ) * z ^ 11 + (-45373 / 1000000 : ℝ) * z ^ 12 + (8521 / 250000 : ℝ) * z ^ 13 + (2693 / 1000000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 0 []).getD 4 0 : ℚ) = (4141 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 0 []).getD 4 0 : ℚ) = (3469 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 0 []).getD 4 0 : ℚ) = (-303 / 200000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 0 []).getD 4 0 : ℚ) = (7 / 15625 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 0 []).getD 4 0 : ℚ) = (-59 / 500000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 0 []).getD 4 0 : ℚ) = (3 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 0 []).getD 4 0 : ℚ) = (-7 / 1000000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 0 []).getD 4 0 : ℚ) = (1 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_4 (z : ℝ) : a1Val z 0 6 = (-1523 / 1000000 : ℝ) + (-3011 / 250000 : ℝ) * z + (12171 / 1000000 : ℝ) * z ^ 2 + (-13169 / 125000 : ℝ) * z ^ 3 + (125953 / 1000000 : ℝ) * z ^ 4 + (-90797 / 250000 : ℝ) * z ^ 5 + (347303 / 1000000 : ℝ) * z ^ 6 + (-34759 / 62500 : ℝ) * z ^ 7 + (347303 / 1000000 : ℝ) * z ^ 8 + (-90797 / 250000 : ℝ) * z ^ 9 + (125953 / 1000000 : ℝ) * z ^ 10 + (-13169 / 125000 : ℝ) * z ^ 11 + (12171 / 1000000 : ℝ) * z ^ 12 + (-3011 / 250000 : ℝ) * z ^ 13 + (-1523 / 1000000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 0 []).getD 6 0 : ℚ) = (-3493 / 1000000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 0 []).getD 6 0 : ℚ) = (-19 / 15625 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 0 []).getD 6 0 : ℚ) = (541 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 0 []).getD 6 0 : ℚ) = (-79 / 500000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 0 []).getD 6 0 : ℚ) = (41 / 1000000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 0 []).getD 6 0 : ℚ) = (-1 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 0 []).getD 6 0 : ℚ) = (3 / 1000000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 0 []).getD 6 0 : ℚ) = (-1 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_5 (z : ℝ) : a1Val z 0 8 = (-5721 / 1000000 : ℝ) + (-9063 / 125000 : ℝ) * z + (19277 / 200000 : ℝ) * z ^ 2 + (-39349 / 62500 : ℝ) * z ^ 3 + (803939 / 1000000 : ℝ) * z ^ 4 + (-264329 / 125000 : ℝ) * z ^ 5 + (2070069 / 1000000 : ℝ) * z ^ 6 + (-19879 / 6250 : ℝ) * z ^ 7 + (2070069 / 1000000 : ℝ) * z ^ 8 + (-264329 / 125000 : ℝ) * z ^ 9 + (803939 / 1000000 : ℝ) * z ^ 10 + (-39349 / 62500 : ℝ) * z ^ 11 + (19277 / 200000 : ℝ) * z ^ 12 + (-9063 / 125000 : ℝ) * z ^ 13 + (-5721 / 1000000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 0 []).getD 8 0 : ℚ) = (-8809 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 0 []).getD 8 0 : ℚ) = (-7391 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 0 []).getD 8 0 : ℚ) = (3223 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 0 []).getD 8 0 : ℚ) = (-19 / 20000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 0 []).getD 8 0 : ℚ) = (1 / 4000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 0 []).getD 8 0 : ℚ) = (-63 / 1000000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 0 []).getD 8 0 : ℚ) = (1 / 62500 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 0 []).getD 8 0 : ℚ) = (-1 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_6 (z : ℝ) : a1Val z 2 2 = (1739 / 500000 : ℝ) + (24309 / 250000 : ℝ) * z + (-79683 / 500000 : ℝ) * z ^ 2 + (106207 / 125000 : ℝ) * z ^ 3 + (-591209 / 500000 : ℝ) * z ^ 4 + (143839 / 50000 : ℝ) * z ^ 5 + (-1494111 / 500000 : ℝ) * z ^ 6 + (271689 / 62500 : ℝ) * z ^ 7 + (-1494111 / 500000 : ℝ) * z ^ 8 + (143839 / 50000 : ℝ) * z ^ 9 + (-591209 / 500000 : ℝ) * z ^ 10 + (106207 / 125000 : ℝ) * z ^ 11 + (-79683 / 500000 : ℝ) * z ^ 12 + (24309 / 250000 : ℝ) * z ^ 13 + (1739 / 500000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 2 []).getD 2 0 : ℚ) = (4859 / 250000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 2 []).getD 2 0 : ℚ) = (1243 / 125000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 2 []).getD 2 0 : ℚ) = (-2141 / 500000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 2 []).getD 2 0 : ℚ) = (319 / 250000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 2 []).getD 2 0 : ℚ) = (-341 / 1000000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 2 []).getD 2 0 : ℚ) = (87 / 1000000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 2 []).getD 2 0 : ℚ) = (-11 / 500000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 2 []).getD 2 0 : ℚ) = (3 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_7 (z : ℝ) : a1Val z 2 3 = (-1841 / 250000 : ℝ) + (-51663 / 250000 : ℝ) * z + (84489 / 250000 : ℝ) * z ^ 2 + (-225269 / 125000 : ℝ) * z ^ 3 + (624667 / 250000 : ℝ) * z ^ 4 + (-1519713 / 250000 : ℝ) * z ^ 5 + (1571789 / 250000 : ℝ) * z ^ 6 + (-572707 / 62500 : ℝ) * z ^ 7 + (1571789 / 250000 : ℝ) * z ^ 8 + (-1519713 / 250000 : ℝ) * z ^ 9 + (624667 / 250000 : ℝ) * z ^ 10 + (-225269 / 125000 : ℝ) * z ^ 11 + (84489 / 250000 : ℝ) * z ^ 12 + (-51663 / 250000 : ℝ) * z ^ 13 + (-1841 / 250000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 2 []).getD 3 0 : ℚ) = (-20653 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 2 []).getD 3 0 : ℚ) = (-21171 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 2 []).getD 3 0 : ℚ) = (9099 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 2 []).getD 3 0 : ℚ) = (-2707 / 1000000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 2 []).getD 3 0 : ℚ) = (361 / 500000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 2 []).getD 3 0 : ℚ) = (-37 / 200000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 2 []).getD 3 0 : ℚ) = (23 / 500000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 2 []).getD 3 0 : ℚ) = (-3 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_8 (z : ℝ) : a1Val z 2 4 = (-1739 / 500000 : ℝ) + (-24309 / 250000 : ℝ) * z + (79683 / 500000 : ℝ) * z ^ 2 + (-106207 / 125000 : ℝ) * z ^ 3 + (591209 / 500000 : ℝ) * z ^ 4 + (-143839 / 50000 : ℝ) * z ^ 5 + (1494111 / 500000 : ℝ) * z ^ 6 + (-271689 / 62500 : ℝ) * z ^ 7 + (1494111 / 500000 : ℝ) * z ^ 8 + (-143839 / 50000 : ℝ) * z ^ 9 + (591209 / 500000 : ℝ) * z ^ 10 + (-106207 / 125000 : ℝ) * z ^ 11 + (79683 / 500000 : ℝ) * z ^ 12 + (-24309 / 250000 : ℝ) * z ^ 13 + (-1739 / 500000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 2 []).getD 4 0 : ℚ) = (-4859 / 250000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 2 []).getD 4 0 : ℚ) = (-1243 / 125000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 2 []).getD 4 0 : ℚ) = (2141 / 500000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 2 []).getD 4 0 : ℚ) = (-319 / 250000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 2 []).getD 4 0 : ℚ) = (341 / 1000000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 2 []).getD 4 0 : ℚ) = (-87 / 1000000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 2 []).getD 4 0 : ℚ) = (11 / 500000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 2 []).getD 4 0 : ℚ) = (-3 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_9 (z : ℝ) : a1Val z 2 8 = (1841 / 250000 : ℝ) + (51663 / 250000 : ℝ) * z + (-84489 / 250000 : ℝ) * z ^ 2 + (225269 / 125000 : ℝ) * z ^ 3 + (-624667 / 250000 : ℝ) * z ^ 4 + (1519713 / 250000 : ℝ) * z ^ 5 + (-1571789 / 250000 : ℝ) * z ^ 6 + (572707 / 62500 : ℝ) * z ^ 7 + (-1571789 / 250000 : ℝ) * z ^ 8 + (1519713 / 250000 : ℝ) * z ^ 9 + (-624667 / 250000 : ℝ) * z ^ 10 + (225269 / 125000 : ℝ) * z ^ 11 + (-84489 / 250000 : ℝ) * z ^ 12 + (51663 / 250000 : ℝ) * z ^ 13 + (1841 / 250000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 2 []).getD 8 0 : ℚ) = (20653 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 2 []).getD 8 0 : ℚ) = (21171 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 2 []).getD 8 0 : ℚ) = (-9099 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 2 []).getD 8 0 : ℚ) = (2707 / 1000000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 2 []).getD 8 0 : ℚ) = (-361 / 500000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 2 []).getD 8 0 : ℚ) = (37 / 200000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 2 []).getD 8 0 : ℚ) = (-23 / 500000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 2 []).getD 8 0 : ℚ) = (3 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_10 (z : ℝ) : a1Val z 3 3 = (3119 / 200000 : ℝ) + (109803 / 250000 : ℝ) * z + (-716707 / 1000000 : ℝ) * z ^ 2 + (477889 / 125000 : ℝ) * z ^ 3 + (-5283849 / 1000000 : ℝ) * z ^ 4 + (3214277 / 250000 : ℝ) * z ^ 5 + (-13248383 / 1000000 : ℝ) * z ^ 6 + (1208727 / 62500 : ℝ) * z ^ 7 + (-13248383 / 1000000 : ℝ) * z ^ 8 + (3214277 / 250000 : ℝ) * z ^ 9 + (-5283849 / 1000000 : ℝ) * z ^ 10 + (477889 / 125000 : ℝ) * z ^ 11 + (-716707 / 1000000 : ℝ) * z ^ 12 + (109803 / 250000 : ℝ) * z ^ 13 + (3119 / 200000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 3 []).getD 3 0 : ℚ) = (5487 / 62500 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 3 []).getD 3 0 : ℚ) = (1803 / 40000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 3 []).getD 3 0 : ℚ) = (-19337 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 3 []).getD 3 0 : ℚ) = (359 / 62500 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 3 []).getD 3 0 : ℚ) = (-1529 / 1000000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 3 []).getD 3 0 : ℚ) = (39 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 3 []).getD 3 0 : ℚ) = (-49 / 500000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 3 []).getD 3 0 : ℚ) = (3 / 125000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_rep_11 (z : ℝ) : a1Val z 3 8 = (-3119 / 200000 : ℝ) + (-109803 / 250000 : ℝ) * z + (716707 / 1000000 : ℝ) * z ^ 2 + (-477889 / 125000 : ℝ) * z ^ 3 + (5283849 / 1000000 : ℝ) * z ^ 4 + (-3214277 / 250000 : ℝ) * z ^ 5 + (13248383 / 1000000 : ℝ) * z ^ 6 + (-1208727 / 62500 : ℝ) * z ^ 7 + (13248383 / 1000000 : ℝ) * z ^ 8 + (-3214277 / 250000 : ℝ) * z ^ 9 + (5283849 / 1000000 : ℝ) * z ^ 10 + (-477889 / 125000 : ℝ) * z ^ 11 + (716707 / 1000000 : ℝ) * z ^ 12 + (-109803 / 250000 : ℝ) * z ^ 13 + (-3119 / 200000 : ℝ) * z ^ 14 := by
  unfold a1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 3 []).getD 8 0 : ℚ) = (-5487 / 62500 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 3 []).getD 8 0 : ℚ) = (-1803 / 40000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 3 []).getD 8 0 : ℚ) = (19337 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 3 []).getD 8 0 : ℚ) = (-359 / 62500 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 3 []).getD 8 0 : ℚ) = (1529 / 1000000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 3 []).getD 8 0 : ℚ) = (-39 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 3 []).getD 8 0 : ℚ) = (49 / 500000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 3 []).getD 8 0 : ℚ) = (-3 / 125000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem a1Val_0_5 (z : ℝ) : a1Val z 0 5 = (1523 / 1000000 : ℝ) + (3011 / 250000 : ℝ) * z + (-12171 / 1000000 : ℝ) * z ^ 2 + (13169 / 125000 : ℝ) * z ^ 3 + (-125953 / 1000000 : ℝ) * z ^ 4 + (90797 / 250000 : ℝ) * z ^ 5 + (-347303 / 1000000 : ℝ) * z ^ 6 + (34759 / 62500 : ℝ) * z ^ 7 + (-347303 / 1000000 : ℝ) * z ^ 8 + (90797 / 250000 : ℝ) * z ^ 9 + (-125953 / 1000000 : ℝ) * z ^ 10 + (13169 / 125000 : ℝ) * z ^ 11 + (-12171 / 1000000 : ℝ) * z ^ 12 + (3011 / 250000 : ℝ) * z ^ 13 + (1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 0 5 = a1Val z 0 0 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_0 z]

theorem a1Val_0_6 (z : ℝ) : a1Val z 0 6 = (-1523 / 1000000 : ℝ) + (-3011 / 250000 : ℝ) * z + (12171 / 1000000 : ℝ) * z ^ 2 + (-13169 / 125000 : ℝ) * z ^ 3 + (125953 / 1000000 : ℝ) * z ^ 4 + (-90797 / 250000 : ℝ) * z ^ 5 + (347303 / 1000000 : ℝ) * z ^ 6 + (-34759 / 62500 : ℝ) * z ^ 7 + (347303 / 1000000 : ℝ) * z ^ 8 + (-90797 / 250000 : ℝ) * z ^ 9 + (125953 / 1000000 : ℝ) * z ^ 10 + (-13169 / 125000 : ℝ) * z ^ 11 + (12171 / 1000000 : ℝ) * z ^ 12 + (-3011 / 250000 : ℝ) * z ^ 13 + (-1523 / 1000000 : ℝ) * z ^ 14 := by
  exact a1Val_rep_4 z

theorem a1Val_0_7 (z : ℝ) : a1Val z 0 7 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 0 7 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_0_8 (z : ℝ) : a1Val z 0 8 = (-5721 / 1000000 : ℝ) + (-9063 / 125000 : ℝ) * z + (19277 / 200000 : ℝ) * z ^ 2 + (-39349 / 62500 : ℝ) * z ^ 3 + (803939 / 1000000 : ℝ) * z ^ 4 + (-264329 / 125000 : ℝ) * z ^ 5 + (2070069 / 1000000 : ℝ) * z ^ 6 + (-19879 / 6250 : ℝ) * z ^ 7 + (2070069 / 1000000 : ℝ) * z ^ 8 + (-264329 / 125000 : ℝ) * z ^ 9 + (803939 / 1000000 : ℝ) * z ^ 10 + (-39349 / 62500 : ℝ) * z ^ 11 + (19277 / 200000 : ℝ) * z ^ 12 + (-9063 / 125000 : ℝ) * z ^ 13 + (-5721 / 1000000 : ℝ) * z ^ 14 := by
  exact a1Val_rep_5 z

theorem a1Val_0_9 (z : ℝ) : a1Val z 0 9 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 0 9 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_1_5 (z : ℝ) : a1Val z 1 5 = (1523 / 1000000 : ℝ) + (3011 / 250000 : ℝ) * z + (-12171 / 1000000 : ℝ) * z ^ 2 + (13169 / 125000 : ℝ) * z ^ 3 + (-125953 / 1000000 : ℝ) * z ^ 4 + (90797 / 250000 : ℝ) * z ^ 5 + (-347303 / 1000000 : ℝ) * z ^ 6 + (34759 / 62500 : ℝ) * z ^ 7 + (-347303 / 1000000 : ℝ) * z ^ 8 + (90797 / 250000 : ℝ) * z ^ 9 + (-125953 / 1000000 : ℝ) * z ^ 10 + (13169 / 125000 : ℝ) * z ^ 11 + (-12171 / 1000000 : ℝ) * z ^ 12 + (3011 / 250000 : ℝ) * z ^ 13 + (1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 1 5 = a1Val z 0 0 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_0 z]

theorem a1Val_1_6 (z : ℝ) : a1Val z 1 6 = (-1523 / 1000000 : ℝ) + (-3011 / 250000 : ℝ) * z + (12171 / 1000000 : ℝ) * z ^ 2 + (-13169 / 125000 : ℝ) * z ^ 3 + (125953 / 1000000 : ℝ) * z ^ 4 + (-90797 / 250000 : ℝ) * z ^ 5 + (347303 / 1000000 : ℝ) * z ^ 6 + (-34759 / 62500 : ℝ) * z ^ 7 + (347303 / 1000000 : ℝ) * z ^ 8 + (-90797 / 250000 : ℝ) * z ^ 9 + (125953 / 1000000 : ℝ) * z ^ 10 + (-13169 / 125000 : ℝ) * z ^ 11 + (12171 / 1000000 : ℝ) * z ^ 12 + (-3011 / 250000 : ℝ) * z ^ 13 + (-1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 1 6 = a1Val z 0 6 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_4 z]

theorem a1Val_1_7 (z : ℝ) : a1Val z 1 7 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 1 7 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_1_8 (z : ℝ) : a1Val z 1 8 = (-5721 / 1000000 : ℝ) + (-9063 / 125000 : ℝ) * z + (19277 / 200000 : ℝ) * z ^ 2 + (-39349 / 62500 : ℝ) * z ^ 3 + (803939 / 1000000 : ℝ) * z ^ 4 + (-264329 / 125000 : ℝ) * z ^ 5 + (2070069 / 1000000 : ℝ) * z ^ 6 + (-19879 / 6250 : ℝ) * z ^ 7 + (2070069 / 1000000 : ℝ) * z ^ 8 + (-264329 / 125000 : ℝ) * z ^ 9 + (803939 / 1000000 : ℝ) * z ^ 10 + (-39349 / 62500 : ℝ) * z ^ 11 + (19277 / 200000 : ℝ) * z ^ 12 + (-9063 / 125000 : ℝ) * z ^ 13 + (-5721 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 1 8 = a1Val z 0 8 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_5 z]

theorem a1Val_1_9 (z : ℝ) : a1Val z 1 9 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 1 9 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_2_5 (z : ℝ) : a1Val z 2 5 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 2 5 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_2_6 (z : ℝ) : a1Val z 2 6 = (2693 / 1000000 : ℝ) + (8521 / 250000 : ℝ) * z + (-45373 / 1000000 : ℝ) * z ^ 2 + (37003 / 125000 : ℝ) * z ^ 3 + (-15119 / 40000 : ℝ) * z ^ 4 + (248519 / 250000 : ℝ) * z ^ 5 + (-38969 / 40000 : ℝ) * z ^ 6 + (18713 / 12500 : ℝ) * z ^ 7 + (-38969 / 40000 : ℝ) * z ^ 8 + (248519 / 250000 : ℝ) * z ^ 9 + (-15119 / 40000 : ℝ) * z ^ 10 + (37003 / 125000 : ℝ) * z ^ 11 + (-45373 / 1000000 : ℝ) * z ^ 12 + (8521 / 250000 : ℝ) * z ^ 13 + (2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 2 6 = a1Val z 0 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_3 z]

theorem a1Val_2_7 (z : ℝ) : a1Val z 2 7 = (1739 / 500000 : ℝ) + (24309 / 250000 : ℝ) * z + (-79683 / 500000 : ℝ) * z ^ 2 + (106207 / 125000 : ℝ) * z ^ 3 + (-591209 / 500000 : ℝ) * z ^ 4 + (143839 / 50000 : ℝ) * z ^ 5 + (-1494111 / 500000 : ℝ) * z ^ 6 + (271689 / 62500 : ℝ) * z ^ 7 + (-1494111 / 500000 : ℝ) * z ^ 8 + (143839 / 50000 : ℝ) * z ^ 9 + (-591209 / 500000 : ℝ) * z ^ 10 + (106207 / 125000 : ℝ) * z ^ 11 + (-79683 / 500000 : ℝ) * z ^ 12 + (24309 / 250000 : ℝ) * z ^ 13 + (1739 / 500000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 2 7 = a1Val z 2 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_6 z]

theorem a1Val_2_8 (z : ℝ) : a1Val z 2 8 = (1841 / 250000 : ℝ) + (51663 / 250000 : ℝ) * z + (-84489 / 250000 : ℝ) * z ^ 2 + (225269 / 125000 : ℝ) * z ^ 3 + (-624667 / 250000 : ℝ) * z ^ 4 + (1519713 / 250000 : ℝ) * z ^ 5 + (-1571789 / 250000 : ℝ) * z ^ 6 + (572707 / 62500 : ℝ) * z ^ 7 + (-1571789 / 250000 : ℝ) * z ^ 8 + (1519713 / 250000 : ℝ) * z ^ 9 + (-624667 / 250000 : ℝ) * z ^ 10 + (225269 / 125000 : ℝ) * z ^ 11 + (-84489 / 250000 : ℝ) * z ^ 12 + (51663 / 250000 : ℝ) * z ^ 13 + (1841 / 250000 : ℝ) * z ^ 14 := by
  exact a1Val_rep_9 z

theorem a1Val_2_9 (z : ℝ) : a1Val z 2 9 = (1739 / 500000 : ℝ) + (24309 / 250000 : ℝ) * z + (-79683 / 500000 : ℝ) * z ^ 2 + (106207 / 125000 : ℝ) * z ^ 3 + (-591209 / 500000 : ℝ) * z ^ 4 + (143839 / 50000 : ℝ) * z ^ 5 + (-1494111 / 500000 : ℝ) * z ^ 6 + (271689 / 62500 : ℝ) * z ^ 7 + (-1494111 / 500000 : ℝ) * z ^ 8 + (143839 / 50000 : ℝ) * z ^ 9 + (-591209 / 500000 : ℝ) * z ^ 10 + (106207 / 125000 : ℝ) * z ^ 11 + (-79683 / 500000 : ℝ) * z ^ 12 + (24309 / 250000 : ℝ) * z ^ 13 + (1739 / 500000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 2 9 = a1Val z 2 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_6 z]

theorem a1Val_3_5 (z : ℝ) : a1Val z 3 5 = (5721 / 1000000 : ℝ) + (9063 / 125000 : ℝ) * z + (-19277 / 200000 : ℝ) * z ^ 2 + (39349 / 62500 : ℝ) * z ^ 3 + (-803939 / 1000000 : ℝ) * z ^ 4 + (264329 / 125000 : ℝ) * z ^ 5 + (-2070069 / 1000000 : ℝ) * z ^ 6 + (19879 / 6250 : ℝ) * z ^ 7 + (-2070069 / 1000000 : ℝ) * z ^ 8 + (264329 / 125000 : ℝ) * z ^ 9 + (-803939 / 1000000 : ℝ) * z ^ 10 + (39349 / 62500 : ℝ) * z ^ 11 + (-19277 / 200000 : ℝ) * z ^ 12 + (9063 / 125000 : ℝ) * z ^ 13 + (5721 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 3 5 = a1Val z 0 3 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_2 z]

theorem a1Val_3_6 (z : ℝ) : a1Val z 3 6 = (-5721 / 1000000 : ℝ) + (-9063 / 125000 : ℝ) * z + (19277 / 200000 : ℝ) * z ^ 2 + (-39349 / 62500 : ℝ) * z ^ 3 + (803939 / 1000000 : ℝ) * z ^ 4 + (-264329 / 125000 : ℝ) * z ^ 5 + (2070069 / 1000000 : ℝ) * z ^ 6 + (-19879 / 6250 : ℝ) * z ^ 7 + (2070069 / 1000000 : ℝ) * z ^ 8 + (-264329 / 125000 : ℝ) * z ^ 9 + (803939 / 1000000 : ℝ) * z ^ 10 + (-39349 / 62500 : ℝ) * z ^ 11 + (19277 / 200000 : ℝ) * z ^ 12 + (-9063 / 125000 : ℝ) * z ^ 13 + (-5721 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 3 6 = a1Val z 0 8 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_5 z]

theorem a1Val_3_7 (z : ℝ) : a1Val z 3 7 = (-1841 / 250000 : ℝ) + (-51663 / 250000 : ℝ) * z + (84489 / 250000 : ℝ) * z ^ 2 + (-225269 / 125000 : ℝ) * z ^ 3 + (624667 / 250000 : ℝ) * z ^ 4 + (-1519713 / 250000 : ℝ) * z ^ 5 + (1571789 / 250000 : ℝ) * z ^ 6 + (-572707 / 62500 : ℝ) * z ^ 7 + (1571789 / 250000 : ℝ) * z ^ 8 + (-1519713 / 250000 : ℝ) * z ^ 9 + (624667 / 250000 : ℝ) * z ^ 10 + (-225269 / 125000 : ℝ) * z ^ 11 + (84489 / 250000 : ℝ) * z ^ 12 + (-51663 / 250000 : ℝ) * z ^ 13 + (-1841 / 250000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 3 7 = a1Val z 2 3 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_7 z]

theorem a1Val_3_8 (z : ℝ) : a1Val z 3 8 = (-3119 / 200000 : ℝ) + (-109803 / 250000 : ℝ) * z + (716707 / 1000000 : ℝ) * z ^ 2 + (-477889 / 125000 : ℝ) * z ^ 3 + (5283849 / 1000000 : ℝ) * z ^ 4 + (-3214277 / 250000 : ℝ) * z ^ 5 + (13248383 / 1000000 : ℝ) * z ^ 6 + (-1208727 / 62500 : ℝ) * z ^ 7 + (13248383 / 1000000 : ℝ) * z ^ 8 + (-3214277 / 250000 : ℝ) * z ^ 9 + (5283849 / 1000000 : ℝ) * z ^ 10 + (-477889 / 125000 : ℝ) * z ^ 11 + (716707 / 1000000 : ℝ) * z ^ 12 + (-109803 / 250000 : ℝ) * z ^ 13 + (-3119 / 200000 : ℝ) * z ^ 14 := by
  exact a1Val_rep_11 z

theorem a1Val_3_9 (z : ℝ) : a1Val z 3 9 = (-1841 / 250000 : ℝ) + (-51663 / 250000 : ℝ) * z + (84489 / 250000 : ℝ) * z ^ 2 + (-225269 / 125000 : ℝ) * z ^ 3 + (624667 / 250000 : ℝ) * z ^ 4 + (-1519713 / 250000 : ℝ) * z ^ 5 + (1571789 / 250000 : ℝ) * z ^ 6 + (-572707 / 62500 : ℝ) * z ^ 7 + (1571789 / 250000 : ℝ) * z ^ 8 + (-1519713 / 250000 : ℝ) * z ^ 9 + (624667 / 250000 : ℝ) * z ^ 10 + (-225269 / 125000 : ℝ) * z ^ 11 + (84489 / 250000 : ℝ) * z ^ 12 + (-51663 / 250000 : ℝ) * z ^ 13 + (-1841 / 250000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 3 9 = a1Val z 2 3 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_7 z]

theorem a1Val_4_5 (z : ℝ) : a1Val z 4 5 = (2693 / 1000000 : ℝ) + (8521 / 250000 : ℝ) * z + (-45373 / 1000000 : ℝ) * z ^ 2 + (37003 / 125000 : ℝ) * z ^ 3 + (-15119 / 40000 : ℝ) * z ^ 4 + (248519 / 250000 : ℝ) * z ^ 5 + (-38969 / 40000 : ℝ) * z ^ 6 + (18713 / 12500 : ℝ) * z ^ 7 + (-38969 / 40000 : ℝ) * z ^ 8 + (248519 / 250000 : ℝ) * z ^ 9 + (-15119 / 40000 : ℝ) * z ^ 10 + (37003 / 125000 : ℝ) * z ^ 11 + (-45373 / 1000000 : ℝ) * z ^ 12 + (8521 / 250000 : ℝ) * z ^ 13 + (2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 4 5 = a1Val z 0 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_3 z]

theorem a1Val_4_6 (z : ℝ) : a1Val z 4 6 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 4 6 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_4_7 (z : ℝ) : a1Val z 4 7 = (-1739 / 500000 : ℝ) + (-24309 / 250000 : ℝ) * z + (79683 / 500000 : ℝ) * z ^ 2 + (-106207 / 125000 : ℝ) * z ^ 3 + (591209 / 500000 : ℝ) * z ^ 4 + (-143839 / 50000 : ℝ) * z ^ 5 + (1494111 / 500000 : ℝ) * z ^ 6 + (-271689 / 62500 : ℝ) * z ^ 7 + (1494111 / 500000 : ℝ) * z ^ 8 + (-143839 / 50000 : ℝ) * z ^ 9 + (591209 / 500000 : ℝ) * z ^ 10 + (-106207 / 125000 : ℝ) * z ^ 11 + (79683 / 500000 : ℝ) * z ^ 12 + (-24309 / 250000 : ℝ) * z ^ 13 + (-1739 / 500000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 4 7 = a1Val z 2 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_8 z]

theorem a1Val_4_8 (z : ℝ) : a1Val z 4 8 = (-1841 / 250000 : ℝ) + (-51663 / 250000 : ℝ) * z + (84489 / 250000 : ℝ) * z ^ 2 + (-225269 / 125000 : ℝ) * z ^ 3 + (624667 / 250000 : ℝ) * z ^ 4 + (-1519713 / 250000 : ℝ) * z ^ 5 + (1571789 / 250000 : ℝ) * z ^ 6 + (-572707 / 62500 : ℝ) * z ^ 7 + (1571789 / 250000 : ℝ) * z ^ 8 + (-1519713 / 250000 : ℝ) * z ^ 9 + (624667 / 250000 : ℝ) * z ^ 10 + (-225269 / 125000 : ℝ) * z ^ 11 + (84489 / 250000 : ℝ) * z ^ 12 + (-51663 / 250000 : ℝ) * z ^ 13 + (-1841 / 250000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 4 8 = a1Val z 2 3 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_7 z]

theorem a1Val_4_9 (z : ℝ) : a1Val z 4 9 = (-1739 / 500000 : ℝ) + (-24309 / 250000 : ℝ) * z + (79683 / 500000 : ℝ) * z ^ 2 + (-106207 / 125000 : ℝ) * z ^ 3 + (591209 / 500000 : ℝ) * z ^ 4 + (-143839 / 50000 : ℝ) * z ^ 5 + (1494111 / 500000 : ℝ) * z ^ 6 + (-271689 / 62500 : ℝ) * z ^ 7 + (1494111 / 500000 : ℝ) * z ^ 8 + (-143839 / 50000 : ℝ) * z ^ 9 + (591209 / 500000 : ℝ) * z ^ 10 + (-106207 / 125000 : ℝ) * z ^ 11 + (79683 / 500000 : ℝ) * z ^ 12 + (-24309 / 250000 : ℝ) * z ^ 13 + (-1739 / 500000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 4 9 = a1Val z 2 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_8 z]

theorem a1Val_5_0 (z : ℝ) : a1Val z 5 0 = (1523 / 1000000 : ℝ) + (3011 / 250000 : ℝ) * z + (-12171 / 1000000 : ℝ) * z ^ 2 + (13169 / 125000 : ℝ) * z ^ 3 + (-125953 / 1000000 : ℝ) * z ^ 4 + (90797 / 250000 : ℝ) * z ^ 5 + (-347303 / 1000000 : ℝ) * z ^ 6 + (34759 / 62500 : ℝ) * z ^ 7 + (-347303 / 1000000 : ℝ) * z ^ 8 + (90797 / 250000 : ℝ) * z ^ 9 + (-125953 / 1000000 : ℝ) * z ^ 10 + (13169 / 125000 : ℝ) * z ^ 11 + (-12171 / 1000000 : ℝ) * z ^ 12 + (3011 / 250000 : ℝ) * z ^ 13 + (1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 0 = a1Val z 0 0 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_0 z]

theorem a1Val_5_1 (z : ℝ) : a1Val z 5 1 = (1523 / 1000000 : ℝ) + (3011 / 250000 : ℝ) * z + (-12171 / 1000000 : ℝ) * z ^ 2 + (13169 / 125000 : ℝ) * z ^ 3 + (-125953 / 1000000 : ℝ) * z ^ 4 + (90797 / 250000 : ℝ) * z ^ 5 + (-347303 / 1000000 : ℝ) * z ^ 6 + (34759 / 62500 : ℝ) * z ^ 7 + (-347303 / 1000000 : ℝ) * z ^ 8 + (90797 / 250000 : ℝ) * z ^ 9 + (-125953 / 1000000 : ℝ) * z ^ 10 + (13169 / 125000 : ℝ) * z ^ 11 + (-12171 / 1000000 : ℝ) * z ^ 12 + (3011 / 250000 : ℝ) * z ^ 13 + (1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 1 = a1Val z 0 0 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_0 z]

theorem a1Val_5_2 (z : ℝ) : a1Val z 5 2 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 2 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_5_3 (z : ℝ) : a1Val z 5 3 = (5721 / 1000000 : ℝ) + (9063 / 125000 : ℝ) * z + (-19277 / 200000 : ℝ) * z ^ 2 + (39349 / 62500 : ℝ) * z ^ 3 + (-803939 / 1000000 : ℝ) * z ^ 4 + (264329 / 125000 : ℝ) * z ^ 5 + (-2070069 / 1000000 : ℝ) * z ^ 6 + (19879 / 6250 : ℝ) * z ^ 7 + (-2070069 / 1000000 : ℝ) * z ^ 8 + (264329 / 125000 : ℝ) * z ^ 9 + (-803939 / 1000000 : ℝ) * z ^ 10 + (39349 / 62500 : ℝ) * z ^ 11 + (-19277 / 200000 : ℝ) * z ^ 12 + (9063 / 125000 : ℝ) * z ^ 13 + (5721 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 3 = a1Val z 0 3 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_2 z]

theorem a1Val_5_4 (z : ℝ) : a1Val z 5 4 = (2693 / 1000000 : ℝ) + (8521 / 250000 : ℝ) * z + (-45373 / 1000000 : ℝ) * z ^ 2 + (37003 / 125000 : ℝ) * z ^ 3 + (-15119 / 40000 : ℝ) * z ^ 4 + (248519 / 250000 : ℝ) * z ^ 5 + (-38969 / 40000 : ℝ) * z ^ 6 + (18713 / 12500 : ℝ) * z ^ 7 + (-38969 / 40000 : ℝ) * z ^ 8 + (248519 / 250000 : ℝ) * z ^ 9 + (-15119 / 40000 : ℝ) * z ^ 10 + (37003 / 125000 : ℝ) * z ^ 11 + (-45373 / 1000000 : ℝ) * z ^ 12 + (8521 / 250000 : ℝ) * z ^ 13 + (2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 4 = a1Val z 0 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_3 z]

theorem a1Val_5_5 (z : ℝ) : a1Val z 5 5 = (1523 / 1000000 : ℝ) + (3011 / 250000 : ℝ) * z + (-12171 / 1000000 : ℝ) * z ^ 2 + (13169 / 125000 : ℝ) * z ^ 3 + (-125953 / 1000000 : ℝ) * z ^ 4 + (90797 / 250000 : ℝ) * z ^ 5 + (-347303 / 1000000 : ℝ) * z ^ 6 + (34759 / 62500 : ℝ) * z ^ 7 + (-347303 / 1000000 : ℝ) * z ^ 8 + (90797 / 250000 : ℝ) * z ^ 9 + (-125953 / 1000000 : ℝ) * z ^ 10 + (13169 / 125000 : ℝ) * z ^ 11 + (-12171 / 1000000 : ℝ) * z ^ 12 + (3011 / 250000 : ℝ) * z ^ 13 + (1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 5 = a1Val z 0 0 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_0 z]

theorem a1Val_5_6 (z : ℝ) : a1Val z 5 6 = (-1523 / 1000000 : ℝ) + (-3011 / 250000 : ℝ) * z + (12171 / 1000000 : ℝ) * z ^ 2 + (-13169 / 125000 : ℝ) * z ^ 3 + (125953 / 1000000 : ℝ) * z ^ 4 + (-90797 / 250000 : ℝ) * z ^ 5 + (347303 / 1000000 : ℝ) * z ^ 6 + (-34759 / 62500 : ℝ) * z ^ 7 + (347303 / 1000000 : ℝ) * z ^ 8 + (-90797 / 250000 : ℝ) * z ^ 9 + (125953 / 1000000 : ℝ) * z ^ 10 + (-13169 / 125000 : ℝ) * z ^ 11 + (12171 / 1000000 : ℝ) * z ^ 12 + (-3011 / 250000 : ℝ) * z ^ 13 + (-1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 6 = a1Val z 0 6 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_4 z]

theorem a1Val_5_7 (z : ℝ) : a1Val z 5 7 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 7 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_5_8 (z : ℝ) : a1Val z 5 8 = (-5721 / 1000000 : ℝ) + (-9063 / 125000 : ℝ) * z + (19277 / 200000 : ℝ) * z ^ 2 + (-39349 / 62500 : ℝ) * z ^ 3 + (803939 / 1000000 : ℝ) * z ^ 4 + (-264329 / 125000 : ℝ) * z ^ 5 + (2070069 / 1000000 : ℝ) * z ^ 6 + (-19879 / 6250 : ℝ) * z ^ 7 + (2070069 / 1000000 : ℝ) * z ^ 8 + (-264329 / 125000 : ℝ) * z ^ 9 + (803939 / 1000000 : ℝ) * z ^ 10 + (-39349 / 62500 : ℝ) * z ^ 11 + (19277 / 200000 : ℝ) * z ^ 12 + (-9063 / 125000 : ℝ) * z ^ 13 + (-5721 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 8 = a1Val z 0 8 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_5 z]

theorem a1Val_5_9 (z : ℝ) : a1Val z 5 9 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 5 9 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_6_5 (z : ℝ) : a1Val z 6 5 = (-1523 / 1000000 : ℝ) + (-3011 / 250000 : ℝ) * z + (12171 / 1000000 : ℝ) * z ^ 2 + (-13169 / 125000 : ℝ) * z ^ 3 + (125953 / 1000000 : ℝ) * z ^ 4 + (-90797 / 250000 : ℝ) * z ^ 5 + (347303 / 1000000 : ℝ) * z ^ 6 + (-34759 / 62500 : ℝ) * z ^ 7 + (347303 / 1000000 : ℝ) * z ^ 8 + (-90797 / 250000 : ℝ) * z ^ 9 + (125953 / 1000000 : ℝ) * z ^ 10 + (-13169 / 125000 : ℝ) * z ^ 11 + (12171 / 1000000 : ℝ) * z ^ 12 + (-3011 / 250000 : ℝ) * z ^ 13 + (-1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 6 5 = a1Val z 0 6 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_4 z]

theorem a1Val_6_6 (z : ℝ) : a1Val z 6 6 = (1523 / 1000000 : ℝ) + (3011 / 250000 : ℝ) * z + (-12171 / 1000000 : ℝ) * z ^ 2 + (13169 / 125000 : ℝ) * z ^ 3 + (-125953 / 1000000 : ℝ) * z ^ 4 + (90797 / 250000 : ℝ) * z ^ 5 + (-347303 / 1000000 : ℝ) * z ^ 6 + (34759 / 62500 : ℝ) * z ^ 7 + (-347303 / 1000000 : ℝ) * z ^ 8 + (90797 / 250000 : ℝ) * z ^ 9 + (-125953 / 1000000 : ℝ) * z ^ 10 + (13169 / 125000 : ℝ) * z ^ 11 + (-12171 / 1000000 : ℝ) * z ^ 12 + (3011 / 250000 : ℝ) * z ^ 13 + (1523 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 6 6 = a1Val z 0 0 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_0 z]

theorem a1Val_6_7 (z : ℝ) : a1Val z 6 7 = (2693 / 1000000 : ℝ) + (8521 / 250000 : ℝ) * z + (-45373 / 1000000 : ℝ) * z ^ 2 + (37003 / 125000 : ℝ) * z ^ 3 + (-15119 / 40000 : ℝ) * z ^ 4 + (248519 / 250000 : ℝ) * z ^ 5 + (-38969 / 40000 : ℝ) * z ^ 6 + (18713 / 12500 : ℝ) * z ^ 7 + (-38969 / 40000 : ℝ) * z ^ 8 + (248519 / 250000 : ℝ) * z ^ 9 + (-15119 / 40000 : ℝ) * z ^ 10 + (37003 / 125000 : ℝ) * z ^ 11 + (-45373 / 1000000 : ℝ) * z ^ 12 + (8521 / 250000 : ℝ) * z ^ 13 + (2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 6 7 = a1Val z 0 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_3 z]

theorem a1Val_6_8 (z : ℝ) : a1Val z 6 8 = (5721 / 1000000 : ℝ) + (9063 / 125000 : ℝ) * z + (-19277 / 200000 : ℝ) * z ^ 2 + (39349 / 62500 : ℝ) * z ^ 3 + (-803939 / 1000000 : ℝ) * z ^ 4 + (264329 / 125000 : ℝ) * z ^ 5 + (-2070069 / 1000000 : ℝ) * z ^ 6 + (19879 / 6250 : ℝ) * z ^ 7 + (-2070069 / 1000000 : ℝ) * z ^ 8 + (264329 / 125000 : ℝ) * z ^ 9 + (-803939 / 1000000 : ℝ) * z ^ 10 + (39349 / 62500 : ℝ) * z ^ 11 + (-19277 / 200000 : ℝ) * z ^ 12 + (9063 / 125000 : ℝ) * z ^ 13 + (5721 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 6 8 = a1Val z 0 3 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_2 z]

theorem a1Val_6_9 (z : ℝ) : a1Val z 6 9 = (2693 / 1000000 : ℝ) + (8521 / 250000 : ℝ) * z + (-45373 / 1000000 : ℝ) * z ^ 2 + (37003 / 125000 : ℝ) * z ^ 3 + (-15119 / 40000 : ℝ) * z ^ 4 + (248519 / 250000 : ℝ) * z ^ 5 + (-38969 / 40000 : ℝ) * z ^ 6 + (18713 / 12500 : ℝ) * z ^ 7 + (-38969 / 40000 : ℝ) * z ^ 8 + (248519 / 250000 : ℝ) * z ^ 9 + (-15119 / 40000 : ℝ) * z ^ 10 + (37003 / 125000 : ℝ) * z ^ 11 + (-45373 / 1000000 : ℝ) * z ^ 12 + (8521 / 250000 : ℝ) * z ^ 13 + (2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 6 9 = a1Val z 0 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_3 z]

theorem a1Val_7_5 (z : ℝ) : a1Val z 7 5 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 7 5 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_7_6 (z : ℝ) : a1Val z 7 6 = (2693 / 1000000 : ℝ) + (8521 / 250000 : ℝ) * z + (-45373 / 1000000 : ℝ) * z ^ 2 + (37003 / 125000 : ℝ) * z ^ 3 + (-15119 / 40000 : ℝ) * z ^ 4 + (248519 / 250000 : ℝ) * z ^ 5 + (-38969 / 40000 : ℝ) * z ^ 6 + (18713 / 12500 : ℝ) * z ^ 7 + (-38969 / 40000 : ℝ) * z ^ 8 + (248519 / 250000 : ℝ) * z ^ 9 + (-15119 / 40000 : ℝ) * z ^ 10 + (37003 / 125000 : ℝ) * z ^ 11 + (-45373 / 1000000 : ℝ) * z ^ 12 + (8521 / 250000 : ℝ) * z ^ 13 + (2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 7 6 = a1Val z 0 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_3 z]

theorem a1Val_7_7 (z : ℝ) : a1Val z 7 7 = (1739 / 500000 : ℝ) + (24309 / 250000 : ℝ) * z + (-79683 / 500000 : ℝ) * z ^ 2 + (106207 / 125000 : ℝ) * z ^ 3 + (-591209 / 500000 : ℝ) * z ^ 4 + (143839 / 50000 : ℝ) * z ^ 5 + (-1494111 / 500000 : ℝ) * z ^ 6 + (271689 / 62500 : ℝ) * z ^ 7 + (-1494111 / 500000 : ℝ) * z ^ 8 + (143839 / 50000 : ℝ) * z ^ 9 + (-591209 / 500000 : ℝ) * z ^ 10 + (106207 / 125000 : ℝ) * z ^ 11 + (-79683 / 500000 : ℝ) * z ^ 12 + (24309 / 250000 : ℝ) * z ^ 13 + (1739 / 500000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 7 7 = a1Val z 2 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_6 z]

theorem a1Val_7_8 (z : ℝ) : a1Val z 7 8 = (1841 / 250000 : ℝ) + (51663 / 250000 : ℝ) * z + (-84489 / 250000 : ℝ) * z ^ 2 + (225269 / 125000 : ℝ) * z ^ 3 + (-624667 / 250000 : ℝ) * z ^ 4 + (1519713 / 250000 : ℝ) * z ^ 5 + (-1571789 / 250000 : ℝ) * z ^ 6 + (572707 / 62500 : ℝ) * z ^ 7 + (-1571789 / 250000 : ℝ) * z ^ 8 + (1519713 / 250000 : ℝ) * z ^ 9 + (-624667 / 250000 : ℝ) * z ^ 10 + (225269 / 125000 : ℝ) * z ^ 11 + (-84489 / 250000 : ℝ) * z ^ 12 + (51663 / 250000 : ℝ) * z ^ 13 + (1841 / 250000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 7 8 = a1Val z 2 8 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_9 z]

theorem a1Val_7_9 (z : ℝ) : a1Val z 7 9 = (1739 / 500000 : ℝ) + (24309 / 250000 : ℝ) * z + (-79683 / 500000 : ℝ) * z ^ 2 + (106207 / 125000 : ℝ) * z ^ 3 + (-591209 / 500000 : ℝ) * z ^ 4 + (143839 / 50000 : ℝ) * z ^ 5 + (-1494111 / 500000 : ℝ) * z ^ 6 + (271689 / 62500 : ℝ) * z ^ 7 + (-1494111 / 500000 : ℝ) * z ^ 8 + (143839 / 50000 : ℝ) * z ^ 9 + (-591209 / 500000 : ℝ) * z ^ 10 + (106207 / 125000 : ℝ) * z ^ 11 + (-79683 / 500000 : ℝ) * z ^ 12 + (24309 / 250000 : ℝ) * z ^ 13 + (1739 / 500000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 7 9 = a1Val z 2 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_6 z]

theorem a1Val_8_5 (z : ℝ) : a1Val z 8 5 = (-5721 / 1000000 : ℝ) + (-9063 / 125000 : ℝ) * z + (19277 / 200000 : ℝ) * z ^ 2 + (-39349 / 62500 : ℝ) * z ^ 3 + (803939 / 1000000 : ℝ) * z ^ 4 + (-264329 / 125000 : ℝ) * z ^ 5 + (2070069 / 1000000 : ℝ) * z ^ 6 + (-19879 / 6250 : ℝ) * z ^ 7 + (2070069 / 1000000 : ℝ) * z ^ 8 + (-264329 / 125000 : ℝ) * z ^ 9 + (803939 / 1000000 : ℝ) * z ^ 10 + (-39349 / 62500 : ℝ) * z ^ 11 + (19277 / 200000 : ℝ) * z ^ 12 + (-9063 / 125000 : ℝ) * z ^ 13 + (-5721 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 8 5 = a1Val z 0 8 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_5 z]

theorem a1Val_8_6 (z : ℝ) : a1Val z 8 6 = (5721 / 1000000 : ℝ) + (9063 / 125000 : ℝ) * z + (-19277 / 200000 : ℝ) * z ^ 2 + (39349 / 62500 : ℝ) * z ^ 3 + (-803939 / 1000000 : ℝ) * z ^ 4 + (264329 / 125000 : ℝ) * z ^ 5 + (-2070069 / 1000000 : ℝ) * z ^ 6 + (19879 / 6250 : ℝ) * z ^ 7 + (-2070069 / 1000000 : ℝ) * z ^ 8 + (264329 / 125000 : ℝ) * z ^ 9 + (-803939 / 1000000 : ℝ) * z ^ 10 + (39349 / 62500 : ℝ) * z ^ 11 + (-19277 / 200000 : ℝ) * z ^ 12 + (9063 / 125000 : ℝ) * z ^ 13 + (5721 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 8 6 = a1Val z 0 3 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_2 z]

theorem a1Val_8_7 (z : ℝ) : a1Val z 8 7 = (1841 / 250000 : ℝ) + (51663 / 250000 : ℝ) * z + (-84489 / 250000 : ℝ) * z ^ 2 + (225269 / 125000 : ℝ) * z ^ 3 + (-624667 / 250000 : ℝ) * z ^ 4 + (1519713 / 250000 : ℝ) * z ^ 5 + (-1571789 / 250000 : ℝ) * z ^ 6 + (572707 / 62500 : ℝ) * z ^ 7 + (-1571789 / 250000 : ℝ) * z ^ 8 + (1519713 / 250000 : ℝ) * z ^ 9 + (-624667 / 250000 : ℝ) * z ^ 10 + (225269 / 125000 : ℝ) * z ^ 11 + (-84489 / 250000 : ℝ) * z ^ 12 + (51663 / 250000 : ℝ) * z ^ 13 + (1841 / 250000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 8 7 = a1Val z 2 8 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_9 z]

theorem a1Val_8_8 (z : ℝ) : a1Val z 8 8 = (3119 / 200000 : ℝ) + (109803 / 250000 : ℝ) * z + (-716707 / 1000000 : ℝ) * z ^ 2 + (477889 / 125000 : ℝ) * z ^ 3 + (-5283849 / 1000000 : ℝ) * z ^ 4 + (3214277 / 250000 : ℝ) * z ^ 5 + (-13248383 / 1000000 : ℝ) * z ^ 6 + (1208727 / 62500 : ℝ) * z ^ 7 + (-13248383 / 1000000 : ℝ) * z ^ 8 + (3214277 / 250000 : ℝ) * z ^ 9 + (-5283849 / 1000000 : ℝ) * z ^ 10 + (477889 / 125000 : ℝ) * z ^ 11 + (-716707 / 1000000 : ℝ) * z ^ 12 + (109803 / 250000 : ℝ) * z ^ 13 + (3119 / 200000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 8 8 = a1Val z 3 3 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_10 z]

theorem a1Val_8_9 (z : ℝ) : a1Val z 8 9 = (1841 / 250000 : ℝ) + (51663 / 250000 : ℝ) * z + (-84489 / 250000 : ℝ) * z ^ 2 + (225269 / 125000 : ℝ) * z ^ 3 + (-624667 / 250000 : ℝ) * z ^ 4 + (1519713 / 250000 : ℝ) * z ^ 5 + (-1571789 / 250000 : ℝ) * z ^ 6 + (572707 / 62500 : ℝ) * z ^ 7 + (-1571789 / 250000 : ℝ) * z ^ 8 + (1519713 / 250000 : ℝ) * z ^ 9 + (-624667 / 250000 : ℝ) * z ^ 10 + (225269 / 125000 : ℝ) * z ^ 11 + (-84489 / 250000 : ℝ) * z ^ 12 + (51663 / 250000 : ℝ) * z ^ 13 + (1841 / 250000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 8 9 = a1Val z 2 8 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_9 z]

theorem a1Val_9_5 (z : ℝ) : a1Val z 9 5 = (-2693 / 1000000 : ℝ) + (-8521 / 250000 : ℝ) * z + (45373 / 1000000 : ℝ) * z ^ 2 + (-37003 / 125000 : ℝ) * z ^ 3 + (15119 / 40000 : ℝ) * z ^ 4 + (-248519 / 250000 : ℝ) * z ^ 5 + (38969 / 40000 : ℝ) * z ^ 6 + (-18713 / 12500 : ℝ) * z ^ 7 + (38969 / 40000 : ℝ) * z ^ 8 + (-248519 / 250000 : ℝ) * z ^ 9 + (15119 / 40000 : ℝ) * z ^ 10 + (-37003 / 125000 : ℝ) * z ^ 11 + (45373 / 1000000 : ℝ) * z ^ 12 + (-8521 / 250000 : ℝ) * z ^ 13 + (-2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 9 5 = a1Val z 0 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_1 z]

theorem a1Val_9_6 (z : ℝ) : a1Val z 9 6 = (2693 / 1000000 : ℝ) + (8521 / 250000 : ℝ) * z + (-45373 / 1000000 : ℝ) * z ^ 2 + (37003 / 125000 : ℝ) * z ^ 3 + (-15119 / 40000 : ℝ) * z ^ 4 + (248519 / 250000 : ℝ) * z ^ 5 + (-38969 / 40000 : ℝ) * z ^ 6 + (18713 / 12500 : ℝ) * z ^ 7 + (-38969 / 40000 : ℝ) * z ^ 8 + (248519 / 250000 : ℝ) * z ^ 9 + (-15119 / 40000 : ℝ) * z ^ 10 + (37003 / 125000 : ℝ) * z ^ 11 + (-45373 / 1000000 : ℝ) * z ^ 12 + (8521 / 250000 : ℝ) * z ^ 13 + (2693 / 1000000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 9 6 = a1Val z 0 4 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_3 z]

theorem a1Val_9_7 (z : ℝ) : a1Val z 9 7 = (1739 / 500000 : ℝ) + (24309 / 250000 : ℝ) * z + (-79683 / 500000 : ℝ) * z ^ 2 + (106207 / 125000 : ℝ) * z ^ 3 + (-591209 / 500000 : ℝ) * z ^ 4 + (143839 / 50000 : ℝ) * z ^ 5 + (-1494111 / 500000 : ℝ) * z ^ 6 + (271689 / 62500 : ℝ) * z ^ 7 + (-1494111 / 500000 : ℝ) * z ^ 8 + (143839 / 50000 : ℝ) * z ^ 9 + (-591209 / 500000 : ℝ) * z ^ 10 + (106207 / 125000 : ℝ) * z ^ 11 + (-79683 / 500000 : ℝ) * z ^ 12 + (24309 / 250000 : ℝ) * z ^ 13 + (1739 / 500000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 9 7 = a1Val z 2 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_6 z]

theorem a1Val_9_8 (z : ℝ) : a1Val z 9 8 = (1841 / 250000 : ℝ) + (51663 / 250000 : ℝ) * z + (-84489 / 250000 : ℝ) * z ^ 2 + (225269 / 125000 : ℝ) * z ^ 3 + (-624667 / 250000 : ℝ) * z ^ 4 + (1519713 / 250000 : ℝ) * z ^ 5 + (-1571789 / 250000 : ℝ) * z ^ 6 + (572707 / 62500 : ℝ) * z ^ 7 + (-1571789 / 250000 : ℝ) * z ^ 8 + (1519713 / 250000 : ℝ) * z ^ 9 + (-624667 / 250000 : ℝ) * z ^ 10 + (225269 / 125000 : ℝ) * z ^ 11 + (-84489 / 250000 : ℝ) * z ^ 12 + (51663 / 250000 : ℝ) * z ^ 13 + (1841 / 250000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 9 8 = a1Val z 2 8 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_9 z]

theorem a1Val_9_9 (z : ℝ) : a1Val z 9 9 = (1739 / 500000 : ℝ) + (24309 / 250000 : ℝ) * z + (-79683 / 500000 : ℝ) * z ^ 2 + (106207 / 125000 : ℝ) * z ^ 3 + (-591209 / 500000 : ℝ) * z ^ 4 + (143839 / 50000 : ℝ) * z ^ 5 + (-1494111 / 500000 : ℝ) * z ^ 6 + (271689 / 62500 : ℝ) * z ^ 7 + (-1494111 / 500000 : ℝ) * z ^ 8 + (143839 / 50000 : ℝ) * z ^ 9 + (-591209 / 500000 : ℝ) * z ^ 10 + (106207 / 125000 : ℝ) * z ^ 11 + (-79683 / 500000 : ℝ) * z ^ 12 + (24309 / 250000 : ℝ) * z ^ 13 + (1739 / 500000 : ℝ) * z ^ 14 := by
  have heq : a1Val z 9 9 = a1Val z 2 2 := by
    unfold a1Val c1Val
    rw [Fin.sum_univ_eight, Fin.sum_univ_eight]
    rfl
  rw [heq, a1Val_rep_6 z]

theorem b1Val_5_5 (z : ℝ) : b1Val z 5 5 = (3011 / 500000 : ℝ) + (-1427 / 62500 : ℝ) * z + (45893 / 500000 : ℝ) * z ^ 2 + (-7017 / 31250 : ℝ) * z ^ 3 + (250031 / 500000 : ℝ) * z ^ 4 + (-50973 / 62500 : ℝ) * z ^ 5 + (570377 / 500000 : ℝ) * z ^ 6 + (-19183 / 15625 : ℝ) * z ^ 7 + (570377 / 500000 : ℝ) * z ^ 8 + (-50973 / 62500 : ℝ) * z ^ 9 + (250031 / 500000 : ℝ) * z ^ 10 + (-7017 / 31250 : ℝ) * z ^ 11 + (45893 / 500000 : ℝ) * z ^ 12 + (-1427 / 62500 : ℝ) * z ^ 13 + (3011 / 500000 : ℝ) * z ^ 14 := by
  unfold b1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 5 []).getD 5 0 : ℚ) = (3493 / 1000000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 5 []).getD 5 0 : ℚ) = (19 / 15625 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 5 []).getD 5 0 : ℚ) = (-541 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 5 []).getD 5 0 : ℚ) = (79 / 500000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 5 []).getD 5 0 : ℚ) = (-41 / 1000000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 5 []).getD 5 0 : ℚ) = (1 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 5 []).getD 5 0 : ℚ) = (-3 / 1000000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 5 []).getD 5 0 : ℚ) = (1 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b1Val_5_6 (z : ℝ) : b1Val z 5 6 = (-3011 / 500000 : ℝ) + (1427 / 62500 : ℝ) * z + (-45893 / 500000 : ℝ) * z ^ 2 + (7017 / 31250 : ℝ) * z ^ 3 + (-250031 / 500000 : ℝ) * z ^ 4 + (50973 / 62500 : ℝ) * z ^ 5 + (-570377 / 500000 : ℝ) * z ^ 6 + (19183 / 15625 : ℝ) * z ^ 7 + (-570377 / 500000 : ℝ) * z ^ 8 + (50973 / 62500 : ℝ) * z ^ 9 + (-250031 / 500000 : ℝ) * z ^ 10 + (7017 / 31250 : ℝ) * z ^ 11 + (-45893 / 500000 : ℝ) * z ^ 12 + (1427 / 62500 : ℝ) * z ^ 13 + (-3011 / 500000 : ℝ) * z ^ 14 := by
  unfold b1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 5 []).getD 6 0 : ℚ) = (-3493 / 1000000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 5 []).getD 6 0 : ℚ) = (-19 / 15625 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 5 []).getD 6 0 : ℚ) = (541 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 5 []).getD 6 0 : ℚ) = (-79 / 500000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 5 []).getD 6 0 : ℚ) = (41 / 1000000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 5 []).getD 6 0 : ℚ) = (-1 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 5 []).getD 6 0 : ℚ) = (3 / 1000000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 5 []).getD 6 0 : ℚ) = (-1 / 1000000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b1Val_5_7 (z : ℝ) : b1Val z 5 7 = (-8521 / 500000 : ℝ) + (2007 / 31250 : ℝ) * z + (-128287 / 500000 : ℝ) * z ^ 2 + (1913 / 3125 : ℝ) * z ^ 3 + (-668061 / 500000 : ℝ) * z ^ 4 + (66521 / 31250 : ℝ) * z ^ 5 + (-1479739 / 500000 : ℝ) * z ^ 6 + (49398 / 15625 : ℝ) * z ^ 7 + (-1479739 / 500000 : ℝ) * z ^ 8 + (66521 / 31250 : ℝ) * z ^ 9 + (-668061 / 500000 : ℝ) * z ^ 10 + (1913 / 3125 : ℝ) * z ^ 11 + (-128287 / 500000 : ℝ) * z ^ 12 + (2007 / 31250 : ℝ) * z ^ 13 + (-8521 / 500000 : ℝ) * z ^ 14 := by
  unfold b1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 5 []).getD 7 0 : ℚ) = (-4141 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 5 []).getD 7 0 : ℚ) = (-3469 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 5 []).getD 7 0 : ℚ) = (303 / 200000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 5 []).getD 7 0 : ℚ) = (-7 / 15625 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 5 []).getD 7 0 : ℚ) = (59 / 500000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 5 []).getD 7 0 : ℚ) = (-3 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 5 []).getD 7 0 : ℚ) = (7 / 1000000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 5 []).getD 7 0 : ℚ) = (-1 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b1Val_5_8 (z : ℝ) : b1Val z 5 8 = (-9063 / 250000 : ℝ) + (8527 / 62500 : ℝ) * z + (-136401 / 250000 : ℝ) * z ^ 2 + (40701 / 31250 : ℝ) * z ^ 3 + (-710643 / 250000 : ℝ) * z ^ 4 + (282657 / 62500 : ℝ) * z ^ 5 + (-1570709 / 250000 : ℝ) * z ^ 6 + (104891 / 15625 : ℝ) * z ^ 7 + (-1570709 / 250000 : ℝ) * z ^ 8 + (282657 / 62500 : ℝ) * z ^ 9 + (-710643 / 250000 : ℝ) * z ^ 10 + (40701 / 31250 : ℝ) * z ^ 11 + (-136401 / 250000 : ℝ) * z ^ 12 + (8527 / 62500 : ℝ) * z ^ 13 + (-9063 / 250000 : ℝ) * z ^ 14 := by
  unfold b1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 5 []).getD 8 0 : ℚ) = (-8809 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 5 []).getD 8 0 : ℚ) = (-7391 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 5 []).getD 8 0 : ℚ) = (3223 / 1000000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 5 []).getD 8 0 : ℚ) = (-19 / 20000 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 5 []).getD 8 0 : ℚ) = (1 / 4000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 5 []).getD 8 0 : ℚ) = (-63 / 1000000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 5 []).getD 8 0 : ℚ) = (1 / 62500 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 5 []).getD 8 0 : ℚ) = (-1 / 250000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem b1Val_5_9 (z : ℝ) : b1Val z 5 9 = (-8521 / 500000 : ℝ) + (2007 / 31250 : ℝ) * z + (-128287 / 500000 : ℝ) * z ^ 2 + (1913 / 3125 : ℝ) * z ^ 3 + (-668061 / 500000 : ℝ) * z ^ 4 + (66521 / 31250 : ℝ) * z ^ 5 + (-1479739 / 500000 : ℝ) * z ^ 6 + (49398 / 15625 : ℝ) * z ^ 7 + (-1479739 / 500000 : ℝ) * z ^ 8 + (66521 / 31250 : ℝ) * z ^ 9 + (-668061 / 500000 : ℝ) * z ^ 10 + (1913 / 3125 : ℝ) * z ^ 11 + (-128287 / 500000 : ℝ) * z ^ 12 + (2007 / 31250 : ℝ) * z ^ 13 + (-8521 / 500000 : ℝ) * z ^ 14 := by
  unfold b1Val c1Val
  rw [Fin.sum_univ_eight]
  have h0 : (((raw1L.getD 0 []).getD 5 []).getD 9 0 : ℚ) = (-4141 / 500000 : ℚ) := rfl
  have h1 : (((raw1L.getD 1 []).getD 5 []).getD 9 0 : ℚ) = (-3469 / 1000000 : ℚ) := rfl
  have h2 : (((raw1L.getD 2 []).getD 5 []).getD 9 0 : ℚ) = (303 / 200000 : ℚ) := rfl
  have h3 : (((raw1L.getD 3 []).getD 5 []).getD 9 0 : ℚ) = (-7 / 15625 : ℚ) := rfl
  have h4 : (((raw1L.getD 4 []).getD 5 []).getD 9 0 : ℚ) = (59 / 500000 : ℚ) := rfl
  have h5 : (((raw1L.getD 5 []).getD 5 []).getD 9 0 : ℚ) = (-3 / 100000 : ℚ) := rfl
  have h6 : (((raw1L.getD 6 []).getD 5 []).getD 9 0 : ℚ) = (7 / 1000000 : ℚ) := rfl
  have h7 : (((raw1L.getD 7 []).getD 5 []).getD 9 0 : ℚ) = (-1 / 500000 : ℚ) := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod, Nat.reduceMod, h0, h1, h2, h3, h4, h5, h6, h7]
  push_cast
  ring

theorem pget_5_5 : B557.pget B557.P_g1 5 5 = (195781500000000000 : ℤ) :: (0 : ℤ) :: (7889867237061000000 : ℤ) :: (12588515262000000 : ℤ) :: (135381453446476087323 : ℤ) :: (268098165462236976 : ℤ) :: (1359304752417358612952 : ℤ) :: (2544471357761909712 : ℤ) :: (9167200743723560781394 : ℤ) :: (13621144329200801104 : ℤ) :: (44843317025580905561816 : ℤ) :: (40338638622631698352 : ℤ) :: (166945020768898658934591 : ℤ) :: (26225505491177388352 : ℤ) :: (488409596754784634943584 : ℤ) :: (-337236586919866249664 : ℤ) :: (1148001435380339684075736 : ℤ) :: (-1792497133391931437248 : ℤ) :: (2201701229584580095623840 : ℤ) :: (-5133384692978197474880 : ℤ) :: (3482095519911484447996838 : ℤ) :: (-9924753460892390581600 : ℤ) :: (4572763295933974368223504 : ℤ) :: (-13690464857975654291104 : ℤ) :: (5005479898339331288316844 : ℤ) :: (-13690464857975654291104 : ℤ) :: (4572763295933974368223504 : ℤ) :: (-9924753460892390581600 : ℤ) :: (3482095519911484447996838 : ℤ) :: (-5133384692978197474880 : ℤ) :: (2201701229584580095623840 : ℤ) :: (-1792497133391931437248 : ℤ) :: (1148001435380339684075736 : ℤ) :: (-337236586919866249664 : ℤ) :: (488409596754784634943584 : ℤ) :: (26225505491177388352 : ℤ) :: (166945020768898658934591 : ℤ) :: (40338638622631698352 : ℤ) :: (44843317025580905561816 : ℤ) :: (13621144329200801104 : ℤ) :: (9167200743723560781394 : ℤ) :: (2544471357761909712 : ℤ) :: (1359304752417358612952 : ℤ) :: (268098165462236976 : ℤ) :: (135381453446476087323 : ℤ) :: (12588515262000000 : ℤ) :: (7889867237061000000 : ℤ) :: (0 : ℤ) :: (195781500000000000 : ℤ) :: [] := by decide

theorem pev_5_5 (z : ℝ) :
    B557.pev (B557.pget B557.P_g1 5 5) z = (195781500000000000 : ℝ) + (7889867237061000000 : ℝ) * z ^ 2 + (12588515262000000 : ℝ) * z ^ 3 + (135381453446476087323 : ℝ) * z ^ 4 + (268098165462236976 : ℝ) * z ^ 5 + (1359304752417358612952 : ℝ) * z ^ 6 + (2544471357761909712 : ℝ) * z ^ 7 + (9167200743723560781394 : ℝ) * z ^ 8 + (13621144329200801104 : ℝ) * z ^ 9 + (44843317025580905561816 : ℝ) * z ^ 10 + (40338638622631698352 : ℝ) * z ^ 11 + (166945020768898658934591 : ℝ) * z ^ 12 + (26225505491177388352 : ℝ) * z ^ 13 + (488409596754784634943584 : ℝ) * z ^ 14 + (-337236586919866249664 : ℝ) * z ^ 15 + (1148001435380339684075736 : ℝ) * z ^ 16 + (-1792497133391931437248 : ℝ) * z ^ 17 + (2201701229584580095623840 : ℝ) * z ^ 18 + (-5133384692978197474880 : ℝ) * z ^ 19 + (3482095519911484447996838 : ℝ) * z ^ 20 + (-9924753460892390581600 : ℝ) * z ^ 21 + (4572763295933974368223504 : ℝ) * z ^ 22 + (-13690464857975654291104 : ℝ) * z ^ 23 + (5005479898339331288316844 : ℝ) * z ^ 24 + (-13690464857975654291104 : ℝ) * z ^ 25 + (4572763295933974368223504 : ℝ) * z ^ 26 + (-9924753460892390581600 : ℝ) * z ^ 27 + (3482095519911484447996838 : ℝ) * z ^ 28 + (-5133384692978197474880 : ℝ) * z ^ 29 + (2201701229584580095623840 : ℝ) * z ^ 30 + (-1792497133391931437248 : ℝ) * z ^ 31 + (1148001435380339684075736 : ℝ) * z ^ 32 + (-337236586919866249664 : ℝ) * z ^ 33 + (488409596754784634943584 : ℝ) * z ^ 34 + (26225505491177388352 : ℝ) * z ^ 35 + (166945020768898658934591 : ℝ) * z ^ 36 + (40338638622631698352 : ℝ) * z ^ 37 + (44843317025580905561816 : ℝ) * z ^ 38 + (13621144329200801104 : ℝ) * z ^ 39 + (9167200743723560781394 : ℝ) * z ^ 40 + (2544471357761909712 : ℝ) * z ^ 41 + (1359304752417358612952 : ℝ) * z ^ 42 + (268098165462236976 : ℝ) * z ^ 43 + (135381453446476087323 : ℝ) * z ^ 44 + (12588515262000000 : ℝ) * z ^ 45 + (7889867237061000000 : ℝ) * z ^ 46 + (195781500000000000 : ℝ) * z ^ 48 := by
  rw [pget_5_5]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_26_26 (z : ℝ) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 2) =
      ((195781500000000000 : ℝ) + (7889867237061000000 : ℝ) * z ^ 2 + (12588515262000000 : ℝ) * z ^ 3 + (135381453446476087323 : ℝ) * z ^ 4 + (268098165462236976 : ℝ) * z ^ 5 + (1359304752417358612952 : ℝ) * z ^ 6 + (2544471357761909712 : ℝ) * z ^ 7 + (9167200743723560781394 : ℝ) * z ^ 8 + (13621144329200801104 : ℝ) * z ^ 9 + (44843317025580905561816 : ℝ) * z ^ 10 + (40338638622631698352 : ℝ) * z ^ 11 + (166945020768898658934591 : ℝ) * z ^ 12 + (26225505491177388352 : ℝ) * z ^ 13 + (488409596754784634943584 : ℝ) * z ^ 14 + (-337236586919866249664 : ℝ) * z ^ 15 + (1148001435380339684075736 : ℝ) * z ^ 16 + (-1792497133391931437248 : ℝ) * z ^ 17 + (2201701229584580095623840 : ℝ) * z ^ 18 + (-5133384692978197474880 : ℝ) * z ^ 19 + (3482095519911484447996838 : ℝ) * z ^ 20 + (-9924753460892390581600 : ℝ) * z ^ 21 + (4572763295933974368223504 : ℝ) * z ^ 22 + (-13690464857975654291104 : ℝ) * z ^ 23 + (5005479898339331288316844 : ℝ) * z ^ 24 + (-13690464857975654291104 : ℝ) * z ^ 25 + (4572763295933974368223504 : ℝ) * z ^ 26 + (-9924753460892390581600 : ℝ) * z ^ 27 + (3482095519911484447996838 : ℝ) * z ^ 28 + (-5133384692978197474880 : ℝ) * z ^ 29 + (2201701229584580095623840 : ℝ) * z ^ 30 + (-1792497133391931437248 : ℝ) * z ^ 31 + (1148001435380339684075736 : ℝ) * z ^ 32 + (-337236586919866249664 : ℝ) * z ^ 33 + (488409596754784634943584 : ℝ) * z ^ 34 + (26225505491177388352 : ℝ) * z ^ 35 + (166945020768898658934591 : ℝ) * z ^ 36 + (40338638622631698352 : ℝ) * z ^ 37 + (44843317025580905561816 : ℝ) * z ^ 38 + (13621144329200801104 : ℝ) * z ^ 39 + (9167200743723560781394 : ℝ) * z ^ 40 + (2544471357761909712 : ℝ) * z ^ 41 + (1359304752417358612952 : ℝ) * z ^ 42 + (268098165462236976 : ℝ) * z ^ 43 + (135381453446476087323 : ℝ) * z ^ 44 + (12588515262000000 : ℝ) * z ^ 45 + (7889867237061000000 : ℝ) * z ^ 46 + (195781500000000000 : ℝ) * z ^ 48) / 9677875000000000 := by
  have hj1 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  unfold Q_of idxL
  rw [CPhysUnit557DenseRows02QSide275.Q_collapse z (Fin.natAdd 24 2) (Fin.natAdd 24 2) tabL denL 1 row26_mem_idxL1 hj1]
  change B557.pev (B557.pget (tabL 1) ((idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val) ((idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val)) z / denL 1 = _
  rw [row26_idxOf_idxL1]
  change B557.pev (B557.pget B557.P_g1 5 5) z / 9677875000000000 = _
  rw [pev_5_5 z]

theorem entry_26_26 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 2) =
      Pclear_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 2) := by
  have hj1 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have h1 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hA26 : A48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 2) = a1Val z 5 5 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1]
  have hA1 : A48_of z raw (Fin.castAdd 24 1) (Fin.natAdd 24 2) = a1Val z 0 5 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ h1.1 hj1, h1.2, hqj]
  have hB26 : B48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 2) = b1Val z 5 5 := by
    rw [B48_of_eq_b1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1]
  have hLA : (ΛL * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 2) = a1Val z 5 5 - a1Val z 0 5 := by
    rw [Lambda_mul_row26, hA26, hA1]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 2) =
      a1Val z 5 0 * a1Val z 0 5 + a1Val z 5 1 * a1Val z 1 5 +
      a1Val z 5 2 * a1Val z 2 5 + a1Val z 5 3 * a1Val z 3 5 +
      a1Val z 5 4 * a1Val z 4 5 + a1Val z 5 5 * a1Val z 5 5 +
      a1Val z 5 6 * a1Val z 6 5 + a1Val z 5 7 * a1Val z 7 5 +
      a1Val z 5 8 * a1Val z 8 5 + a1Val z 5 9 * a1Val z 9 5 := by
    have hm0 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm1 : (Fin.castAdd 24 (5 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (5 : Fin 24)).val = 1 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm2 : (Fin.castAdd 24 (10 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (10 : Fin 24)).val = 2 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm3 : (Fin.castAdd 24 (15 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (15 : Fin 24)).val = 3 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm4 : (Fin.castAdd 24 (20 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (20 : Fin 24)).val = 4 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm5 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 := ⟨row26_mem_idxL1, row26_idxOf_idxL1⟩
    have hm6 : (Fin.natAdd 24 (4 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val = 6 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm7 : (Fin.natAdd 24 (11 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val = 7 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm8 : (Fin.natAdd 24 (12 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val = 8 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm9 : (Fin.natAdd 24 (19 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val = 9 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    rw [A48_of_mul_row26 z raw hraw1 (A48_of z raw) (Fin.natAdd 24 2),
        A48_of_eq_a1Val z raw hraw1 _ _ hm0.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm1.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm2.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm3.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm4.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm5.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm6.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm7.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm8.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm9.1 hj1,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2, hm8.2, hm9.2]
  rw [Q_of_26_26 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN, CPhysUnit557ModeBlockCompression275.mode_square_ii,
    Lambda_ii_2, G2_row_2, rhoL_term4, rhoL_term5,
    hA26, hB26, hLA, A48_Lambda_row26_2 z raw hraw1, hAA,
    Matrix.one_apply, Fin.natAdd_inj]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a1Val_0_5, a1Val_1_5, a1Val_2_5, a1Val_3_5, a1Val_4_5, a1Val_5_0, a1Val_5_1, a1Val_5_2, a1Val_5_3, a1Val_5_4, a1Val_5_5, a1Val_5_6, a1Val_5_7, a1Val_5_8, a1Val_5_9, a1Val_6_5, a1Val_7_5, a1Val_8_5, a1Val_9_5, b1Val_5_5, αL, δL]
  ring

theorem pget_5_6 : B557.pget B557.P_g1 5 6 = (0 : ℤ) :: (0 : ℤ) :: (-1061237061000000 : ℤ) :: (-12588515262000000 : ℤ) :: (14879492553523912677 : ℤ) :: (-268098165462236976 : ℤ) :: (297832953582641387048 : ℤ) :: (-2544471357761909712 : ℤ) :: (2829883835276439218606 : ℤ) :: (-13621144329200801104 : ℤ) :: (16976706960419094438184 : ℤ) :: (-40338638622631698352 : ℤ) :: (72119628905101341065409 : ℤ) :: (-26225505491177388352 : ℤ) :: (230618458379215365056416 : ℤ) :: (337236586919866249664 : ℤ) :: (575992171406160315924264 : ℤ) :: (1792497133391931437248 : ℤ) :: (1150696823371419904376160 : ℤ) :: (5133384692978197474880 : ℤ) :: (1867838060732515552003162 : ℤ) :: (9924753460892390581600 : ℤ) :: (2488416093702025631776496 : ℤ) :: (13690464857975654291104 : ℤ) :: (2736422441286668711683156 : ℤ) :: (13690464857975654291104 : ℤ) :: (2488416093702025631776496 : ℤ) :: (9924753460892390581600 : ℤ) :: (1867838060732515552003162 : ℤ) :: (5133384692978197474880 : ℤ) :: (1150696823371419904376160 : ℤ) :: (1792497133391931437248 : ℤ) :: (575992171406160315924264 : ℤ) :: (337236586919866249664 : ℤ) :: (230618458379215365056416 : ℤ) :: (-26225505491177388352 : ℤ) :: (72119628905101341065409 : ℤ) :: (-40338638622631698352 : ℤ) :: (16976706960419094438184 : ℤ) :: (-13621144329200801104 : ℤ) :: (2829883835276439218606 : ℤ) :: (-2544471357761909712 : ℤ) :: (297832953582641387048 : ℤ) :: (-268098165462236976 : ℤ) :: (14879492553523912677 : ℤ) :: (-12588515262000000 : ℤ) :: (-1061237061000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: [] := by decide

theorem pev_5_6 (z : ℝ) :
    B557.pev (B557.pget B557.P_g1 5 6) z = (-1061237061000000 : ℝ) * z ^ 2 + (-12588515262000000 : ℝ) * z ^ 3 + (14879492553523912677 : ℝ) * z ^ 4 + (-268098165462236976 : ℝ) * z ^ 5 + (297832953582641387048 : ℝ) * z ^ 6 + (-2544471357761909712 : ℝ) * z ^ 7 + (2829883835276439218606 : ℝ) * z ^ 8 + (-13621144329200801104 : ℝ) * z ^ 9 + (16976706960419094438184 : ℝ) * z ^ 10 + (-40338638622631698352 : ℝ) * z ^ 11 + (72119628905101341065409 : ℝ) * z ^ 12 + (-26225505491177388352 : ℝ) * z ^ 13 + (230618458379215365056416 : ℝ) * z ^ 14 + (337236586919866249664 : ℝ) * z ^ 15 + (575992171406160315924264 : ℝ) * z ^ 16 + (1792497133391931437248 : ℝ) * z ^ 17 + (1150696823371419904376160 : ℝ) * z ^ 18 + (5133384692978197474880 : ℝ) * z ^ 19 + (1867838060732515552003162 : ℝ) * z ^ 20 + (9924753460892390581600 : ℝ) * z ^ 21 + (2488416093702025631776496 : ℝ) * z ^ 22 + (13690464857975654291104 : ℝ) * z ^ 23 + (2736422441286668711683156 : ℝ) * z ^ 24 + (13690464857975654291104 : ℝ) * z ^ 25 + (2488416093702025631776496 : ℝ) * z ^ 26 + (9924753460892390581600 : ℝ) * z ^ 27 + (1867838060732515552003162 : ℝ) * z ^ 28 + (5133384692978197474880 : ℝ) * z ^ 29 + (1150696823371419904376160 : ℝ) * z ^ 30 + (1792497133391931437248 : ℝ) * z ^ 31 + (575992171406160315924264 : ℝ) * z ^ 32 + (337236586919866249664 : ℝ) * z ^ 33 + (230618458379215365056416 : ℝ) * z ^ 34 + (-26225505491177388352 : ℝ) * z ^ 35 + (72119628905101341065409 : ℝ) * z ^ 36 + (-40338638622631698352 : ℝ) * z ^ 37 + (16976706960419094438184 : ℝ) * z ^ 38 + (-13621144329200801104 : ℝ) * z ^ 39 + (2829883835276439218606 : ℝ) * z ^ 40 + (-2544471357761909712 : ℝ) * z ^ 41 + (297832953582641387048 : ℝ) * z ^ 42 + (-268098165462236976 : ℝ) * z ^ 43 + (14879492553523912677 : ℝ) * z ^ 44 + (-12588515262000000 : ℝ) * z ^ 45 + (-1061237061000000 : ℝ) * z ^ 46 := by
  rw [pget_5_6]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_26_28 (z : ℝ) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 4) =
      ((-1061237061000000 : ℝ) * z ^ 2 + (-12588515262000000 : ℝ) * z ^ 3 + (14879492553523912677 : ℝ) * z ^ 4 + (-268098165462236976 : ℝ) * z ^ 5 + (297832953582641387048 : ℝ) * z ^ 6 + (-2544471357761909712 : ℝ) * z ^ 7 + (2829883835276439218606 : ℝ) * z ^ 8 + (-13621144329200801104 : ℝ) * z ^ 9 + (16976706960419094438184 : ℝ) * z ^ 10 + (-40338638622631698352 : ℝ) * z ^ 11 + (72119628905101341065409 : ℝ) * z ^ 12 + (-26225505491177388352 : ℝ) * z ^ 13 + (230618458379215365056416 : ℝ) * z ^ 14 + (337236586919866249664 : ℝ) * z ^ 15 + (575992171406160315924264 : ℝ) * z ^ 16 + (1792497133391931437248 : ℝ) * z ^ 17 + (1150696823371419904376160 : ℝ) * z ^ 18 + (5133384692978197474880 : ℝ) * z ^ 19 + (1867838060732515552003162 : ℝ) * z ^ 20 + (9924753460892390581600 : ℝ) * z ^ 21 + (2488416093702025631776496 : ℝ) * z ^ 22 + (13690464857975654291104 : ℝ) * z ^ 23 + (2736422441286668711683156 : ℝ) * z ^ 24 + (13690464857975654291104 : ℝ) * z ^ 25 + (2488416093702025631776496 : ℝ) * z ^ 26 + (9924753460892390581600 : ℝ) * z ^ 27 + (1867838060732515552003162 : ℝ) * z ^ 28 + (5133384692978197474880 : ℝ) * z ^ 29 + (1150696823371419904376160 : ℝ) * z ^ 30 + (1792497133391931437248 : ℝ) * z ^ 31 + (575992171406160315924264 : ℝ) * z ^ 32 + (337236586919866249664 : ℝ) * z ^ 33 + (230618458379215365056416 : ℝ) * z ^ 34 + (-26225505491177388352 : ℝ) * z ^ 35 + (72119628905101341065409 : ℝ) * z ^ 36 + (-40338638622631698352 : ℝ) * z ^ 37 + (16976706960419094438184 : ℝ) * z ^ 38 + (-13621144329200801104 : ℝ) * z ^ 39 + (2829883835276439218606 : ℝ) * z ^ 40 + (-2544471357761909712 : ℝ) * z ^ 41 + (297832953582641387048 : ℝ) * z ^ 42 + (-268098165462236976 : ℝ) * z ^ 43 + (14879492553523912677 : ℝ) * z ^ 44 + (-12588515262000000 : ℝ) * z ^ 45 + (-1061237061000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj1 : (Fin.natAdd 24 (4 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val = 6 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  unfold Q_of idxL
  rw [CPhysUnit557DenseRows02QSide275.Q_collapse z (Fin.natAdd 24 2) (Fin.natAdd 24 4) tabL denL 1 row26_mem_idxL1 hj1]
  change B557.pev (B557.pget (tabL 1) ((idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val) ((idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val)) z / denL 1 = _
  rw [row26_idxOf_idxL1, hqj]
  change B557.pev (B557.pget B557.P_g1 5 6) z / 9677875000000000 = _
  rw [pev_5_6 z]

theorem entry_26_28 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 4) =
      Pclear_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 4) := by
  have hj1 : (Fin.natAdd 24 (4 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val = 6 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have h1 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hA26 : A48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 4) = a1Val z 5 6 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1, hqj]
  have hA1 : A48_of z raw (Fin.castAdd 24 1) (Fin.natAdd 24 4) = a1Val z 0 6 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ h1.1 hj1, h1.2, hqj]
  have hB26 : B48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 4) = b1Val z 5 6 := by
    rw [B48_of_eq_b1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 4) = a1Val z 5 6 - a1Val z 0 6 := by
    rw [Lambda_mul_row26, hA26, hA1]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 4) =
      a1Val z 5 0 * a1Val z 0 6 + a1Val z 5 1 * a1Val z 1 6 +
      a1Val z 5 2 * a1Val z 2 6 + a1Val z 5 3 * a1Val z 3 6 +
      a1Val z 5 4 * a1Val z 4 6 + a1Val z 5 5 * a1Val z 5 6 +
      a1Val z 5 6 * a1Val z 6 6 + a1Val z 5 7 * a1Val z 7 6 +
      a1Val z 5 8 * a1Val z 8 6 + a1Val z 5 9 * a1Val z 9 6 := by
    have hm0 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm1 : (Fin.castAdd 24 (5 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (5 : Fin 24)).val = 1 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm2 : (Fin.castAdd 24 (10 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (10 : Fin 24)).val = 2 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm3 : (Fin.castAdd 24 (15 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (15 : Fin 24)).val = 3 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm4 : (Fin.castAdd 24 (20 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (20 : Fin 24)).val = 4 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm5 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 := ⟨row26_mem_idxL1, row26_idxOf_idxL1⟩
    have hm6 : (Fin.natAdd 24 (4 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val = 6 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm7 : (Fin.natAdd 24 (11 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val = 7 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm8 : (Fin.natAdd 24 (12 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val = 8 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm9 : (Fin.natAdd 24 (19 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val = 9 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    rw [A48_of_mul_row26 z raw hraw1 (A48_of z raw) (Fin.natAdd 24 4),
        A48_of_eq_a1Val z raw hraw1 _ _ hm0.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm1.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm2.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm3.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm4.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm5.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm6.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm7.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm8.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm9.1 hj1,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2, hm8.2, hm9.2]
  rw [Q_of_26_28 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN, CPhysUnit557ModeBlockCompression275.mode_square_ii,
    Lambda_ii_2, G2_row_2, rhoL_term4, rhoL_term5,
    hA26, hB26, hLA, A48_Lambda_row26_4 z raw hraw1, hAA,
    Matrix.one_apply, Fin.natAdd_inj]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a1Val_0_6, a1Val_1_6, a1Val_2_6, a1Val_3_6, a1Val_4_6, a1Val_5_0, a1Val_5_1, a1Val_5_2, a1Val_5_3, a1Val_5_4, a1Val_5_5, a1Val_5_6, a1Val_5_7, a1Val_5_8, a1Val_5_9, a1Val_6_6, a1Val_7_6, a1Val_8_6, a1Val_9_6, b1Val_5_6, αL, δL]
  ring

theorem pget_5_7 : B557.pget B557.P_g1 5 7 = (0 : ℤ) :: (0 : ℤ) :: (-1876501251000000 : ℤ) :: (-35624954682000000 : ℤ) :: (62174292837984030 : ℤ) :: (-710166395110111164 : ℤ) :: (1580053284979000304 : ℤ) :: (-5978771727043068708 : ℤ) :: (14206728012845671444 : ℤ) :: (-24714063088032285956 : ℤ) :: (66121907740133136624 : ℤ) :: (-19880414137161175004 : ℤ) :: (144106178057412715846 : ℤ) :: (362236192613619038544 : ℤ) :: (-147665248769412025216 : ℤ) :: (2421327526278954990000 : ℤ) :: (-2255421797542239556880 : ℤ) :: (8804043401679243825264 : ℤ) :: (-8684256231607024481600 : ℤ) :: (21905731730688063915536 : ℤ) :: (-20548413609481668873828 : ℤ) :: (39622379657720900488888 : ℤ) :: (-33701351561315809760608 : ℤ) :: (53138245683327390382600 : ℤ) :: (-39640630343844965620232 : ℤ) :: (53138245683327390382600 : ℤ) :: (-33701351561315809760608 : ℤ) :: (39622379657720900488888 : ℤ) :: (-20548413609481668873828 : ℤ) :: (21905731730688063915536 : ℤ) :: (-8684256231607024481600 : ℤ) :: (8804043401679243825264 : ℤ) :: (-2255421797542239556880 : ℤ) :: (2421327526278954990000 : ℤ) :: (-147665248769412025216 : ℤ) :: (362236192613619038544 : ℤ) :: (144106178057412715846 : ℤ) :: (-19880414137161175004 : ℤ) :: (66121907740133136624 : ℤ) :: (-24714063088032285956 : ℤ) :: (14206728012845671444 : ℤ) :: (-5978771727043068708 : ℤ) :: (1580053284979000304 : ℤ) :: (-710166395110111164 : ℤ) :: (62174292837984030 : ℤ) :: (-35624954682000000 : ℤ) :: (-1876501251000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: [] := by decide

theorem pev_5_7 (z : ℝ) :
    B557.pev (B557.pget B557.P_g1 5 7) z = (-1876501251000000 : ℝ) * z ^ 2 + (-35624954682000000 : ℝ) * z ^ 3 + (62174292837984030 : ℝ) * z ^ 4 + (-710166395110111164 : ℝ) * z ^ 5 + (1580053284979000304 : ℝ) * z ^ 6 + (-5978771727043068708 : ℝ) * z ^ 7 + (14206728012845671444 : ℝ) * z ^ 8 + (-24714063088032285956 : ℝ) * z ^ 9 + (66121907740133136624 : ℝ) * z ^ 10 + (-19880414137161175004 : ℝ) * z ^ 11 + (144106178057412715846 : ℝ) * z ^ 12 + (362236192613619038544 : ℝ) * z ^ 13 + (-147665248769412025216 : ℝ) * z ^ 14 + (2421327526278954990000 : ℝ) * z ^ 15 + (-2255421797542239556880 : ℝ) * z ^ 16 + (8804043401679243825264 : ℝ) * z ^ 17 + (-8684256231607024481600 : ℝ) * z ^ 18 + (21905731730688063915536 : ℝ) * z ^ 19 + (-20548413609481668873828 : ℝ) * z ^ 20 + (39622379657720900488888 : ℝ) * z ^ 21 + (-33701351561315809760608 : ℝ) * z ^ 22 + (53138245683327390382600 : ℝ) * z ^ 23 + (-39640630343844965620232 : ℝ) * z ^ 24 + (53138245683327390382600 : ℝ) * z ^ 25 + (-33701351561315809760608 : ℝ) * z ^ 26 + (39622379657720900488888 : ℝ) * z ^ 27 + (-20548413609481668873828 : ℝ) * z ^ 28 + (21905731730688063915536 : ℝ) * z ^ 29 + (-8684256231607024481600 : ℝ) * z ^ 30 + (8804043401679243825264 : ℝ) * z ^ 31 + (-2255421797542239556880 : ℝ) * z ^ 32 + (2421327526278954990000 : ℝ) * z ^ 33 + (-147665248769412025216 : ℝ) * z ^ 34 + (362236192613619038544 : ℝ) * z ^ 35 + (144106178057412715846 : ℝ) * z ^ 36 + (-19880414137161175004 : ℝ) * z ^ 37 + (66121907740133136624 : ℝ) * z ^ 38 + (-24714063088032285956 : ℝ) * z ^ 39 + (14206728012845671444 : ℝ) * z ^ 40 + (-5978771727043068708 : ℝ) * z ^ 41 + (1580053284979000304 : ℝ) * z ^ 42 + (-710166395110111164 : ℝ) * z ^ 43 + (62174292837984030 : ℝ) * z ^ 44 + (-35624954682000000 : ℝ) * z ^ 45 + (-1876501251000000 : ℝ) * z ^ 46 := by
  rw [pget_5_7]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_26_35 (z : ℝ) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 11) =
      ((-1876501251000000 : ℝ) * z ^ 2 + (-35624954682000000 : ℝ) * z ^ 3 + (62174292837984030 : ℝ) * z ^ 4 + (-710166395110111164 : ℝ) * z ^ 5 + (1580053284979000304 : ℝ) * z ^ 6 + (-5978771727043068708 : ℝ) * z ^ 7 + (14206728012845671444 : ℝ) * z ^ 8 + (-24714063088032285956 : ℝ) * z ^ 9 + (66121907740133136624 : ℝ) * z ^ 10 + (-19880414137161175004 : ℝ) * z ^ 11 + (144106178057412715846 : ℝ) * z ^ 12 + (362236192613619038544 : ℝ) * z ^ 13 + (-147665248769412025216 : ℝ) * z ^ 14 + (2421327526278954990000 : ℝ) * z ^ 15 + (-2255421797542239556880 : ℝ) * z ^ 16 + (8804043401679243825264 : ℝ) * z ^ 17 + (-8684256231607024481600 : ℝ) * z ^ 18 + (21905731730688063915536 : ℝ) * z ^ 19 + (-20548413609481668873828 : ℝ) * z ^ 20 + (39622379657720900488888 : ℝ) * z ^ 21 + (-33701351561315809760608 : ℝ) * z ^ 22 + (53138245683327390382600 : ℝ) * z ^ 23 + (-39640630343844965620232 : ℝ) * z ^ 24 + (53138245683327390382600 : ℝ) * z ^ 25 + (-33701351561315809760608 : ℝ) * z ^ 26 + (39622379657720900488888 : ℝ) * z ^ 27 + (-20548413609481668873828 : ℝ) * z ^ 28 + (21905731730688063915536 : ℝ) * z ^ 29 + (-8684256231607024481600 : ℝ) * z ^ 30 + (8804043401679243825264 : ℝ) * z ^ 31 + (-2255421797542239556880 : ℝ) * z ^ 32 + (2421327526278954990000 : ℝ) * z ^ 33 + (-147665248769412025216 : ℝ) * z ^ 34 + (362236192613619038544 : ℝ) * z ^ 35 + (144106178057412715846 : ℝ) * z ^ 36 + (-19880414137161175004 : ℝ) * z ^ 37 + (66121907740133136624 : ℝ) * z ^ 38 + (-24714063088032285956 : ℝ) * z ^ 39 + (14206728012845671444 : ℝ) * z ^ 40 + (-5978771727043068708 : ℝ) * z ^ 41 + (1580053284979000304 : ℝ) * z ^ 42 + (-710166395110111164 : ℝ) * z ^ 43 + (62174292837984030 : ℝ) * z ^ 44 + (-35624954682000000 : ℝ) * z ^ 45 + (-1876501251000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj1 : (Fin.natAdd 24 (11 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val = 7 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  unfold Q_of idxL
  rw [CPhysUnit557DenseRows02QSide275.Q_collapse z (Fin.natAdd 24 2) (Fin.natAdd 24 11) tabL denL 1 row26_mem_idxL1 hj1]
  change B557.pev (B557.pget (tabL 1) ((idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val) ((idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val)) z / denL 1 = _
  rw [row26_idxOf_idxL1, hqj]
  change B557.pev (B557.pget B557.P_g1 5 7) z / 9677875000000000 = _
  rw [pev_5_7 z]

theorem entry_26_35 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 11) =
      Pclear_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 11) := by
  have hj1 : (Fin.natAdd 24 (11 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val = 7 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have h1 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hA26 : A48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 11) = a1Val z 5 7 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1, hqj]
  have hA1 : A48_of z raw (Fin.castAdd 24 1) (Fin.natAdd 24 11) = a1Val z 0 7 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ h1.1 hj1, h1.2, hqj]
  have hB26 : B48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 11) = b1Val z 5 7 := by
    rw [B48_of_eq_b1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 11) = a1Val z 5 7 - a1Val z 0 7 := by
    rw [Lambda_mul_row26, hA26, hA1]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 11) =
      a1Val z 5 0 * a1Val z 0 7 + a1Val z 5 1 * a1Val z 1 7 +
      a1Val z 5 2 * a1Val z 2 7 + a1Val z 5 3 * a1Val z 3 7 +
      a1Val z 5 4 * a1Val z 4 7 + a1Val z 5 5 * a1Val z 5 7 +
      a1Val z 5 6 * a1Val z 6 7 + a1Val z 5 7 * a1Val z 7 7 +
      a1Val z 5 8 * a1Val z 8 7 + a1Val z 5 9 * a1Val z 9 7 := by
    have hm0 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm1 : (Fin.castAdd 24 (5 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (5 : Fin 24)).val = 1 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm2 : (Fin.castAdd 24 (10 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (10 : Fin 24)).val = 2 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm3 : (Fin.castAdd 24 (15 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (15 : Fin 24)).val = 3 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm4 : (Fin.castAdd 24 (20 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (20 : Fin 24)).val = 4 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm5 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 := ⟨row26_mem_idxL1, row26_idxOf_idxL1⟩
    have hm6 : (Fin.natAdd 24 (4 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val = 6 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm7 : (Fin.natAdd 24 (11 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val = 7 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm8 : (Fin.natAdd 24 (12 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val = 8 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm9 : (Fin.natAdd 24 (19 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val = 9 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    rw [A48_of_mul_row26 z raw hraw1 (A48_of z raw) (Fin.natAdd 24 11),
        A48_of_eq_a1Val z raw hraw1 _ _ hm0.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm1.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm2.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm3.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm4.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm5.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm6.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm7.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm8.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm9.1 hj1,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2, hm8.2, hm9.2]
  rw [Q_of_26_35 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN, CPhysUnit557ModeBlockCompression275.mode_square_ii,
    Lambda_ii_2, G2_row_2, rhoL_term4, rhoL_term5,
    hA26, hB26, hLA, A48_Lambda_row26_11 z raw hraw1, hAA,
    Matrix.one_apply, Fin.natAdd_inj]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a1Val_0_7, a1Val_1_7, a1Val_2_7, a1Val_3_7, a1Val_4_7, a1Val_5_0, a1Val_5_1, a1Val_5_2, a1Val_5_3, a1Val_5_4, a1Val_5_5, a1Val_5_6, a1Val_5_7, a1Val_5_8, a1Val_5_9, a1Val_6_7, a1Val_7_7, a1Val_8_7, a1Val_9_7, b1Val_5_7, αL, δL]
  ring

theorem pget_5_8 : B557.pget B557.P_g1 5 8 = (0 : ℤ) :: (0 : ℤ) :: (-3986432847000000 : ℤ) :: (3640522057908000000 : ℤ) :: (132074389752827265 : ℤ) :: (69099282954914764308 : ℤ) :: (3358734473053717512 : ℤ) :: (619055800633148341452 : ℤ) :: (30203328614288290326 : ℤ) :: (3477952035492698786924 : ℤ) :: (140509881510870422792 : ℤ) :: (13727018783370954570868 : ℤ) :: (305544973141480152877 : ℤ) :: (40385136638359747340304 : ℤ) :: (-318390968639740524640 : ℤ) :: (91585686214798698819952 : ℤ) :: (-4807856419148418713592 : ℤ) :: (162787197252865256902960 : ℤ) :: (-18480617613509632627488 : ℤ) :: (226655370041768522413392 : ℤ) :: (-43684207819708167728046 : ℤ) :: (240284592776173617704728 : ℤ) :: (-71601016307450090249168 : ℤ) :: (175350232304065972355112 : ℤ) :: (-84200762960334281135676 : ℤ) :: (50512148336065972355112 : ℤ) :: (-71601016307450090249168 : ℤ) :: (-71810617143826382295272 : ℤ) :: (-43684207819708167728046 : ℤ) :: (-133454487558231477586608 : ℤ) :: (-18480617613509632627488 : ℤ) :: (-125300688827134743097040 : ℤ) :: (-4807856419148418713592 : ℤ) :: (-81267045433201301180048 : ℤ) :: (-318390968639740524640 : ℤ) :: (-38839032033640252659696 : ℤ) :: (305544973141480152877 : ℤ) :: (-13810793856629045429132 : ℤ) :: (140509881510870422792 : ℤ) :: (-3583025564507301213076 : ℤ) :: (30203328614288290326 : ℤ) :: (-644487559366851658548 : ℤ) :: (3358734473053717512 : ℤ) :: (-72120269045085235692 : ℤ) :: (132074389752827265 : ℤ) :: (-3792085942092000000 : ℤ) :: (-3986432847000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: [] := by decide

theorem pev_5_8 (z : ℝ) :
    B557.pev (B557.pget B557.P_g1 5 8) z = (-3986432847000000 : ℝ) * z ^ 2 + (3640522057908000000 : ℝ) * z ^ 3 + (132074389752827265 : ℝ) * z ^ 4 + (69099282954914764308 : ℝ) * z ^ 5 + (3358734473053717512 : ℝ) * z ^ 6 + (619055800633148341452 : ℝ) * z ^ 7 + (30203328614288290326 : ℝ) * z ^ 8 + (3477952035492698786924 : ℝ) * z ^ 9 + (140509881510870422792 : ℝ) * z ^ 10 + (13727018783370954570868 : ℝ) * z ^ 11 + (305544973141480152877 : ℝ) * z ^ 12 + (40385136638359747340304 : ℝ) * z ^ 13 + (-318390968639740524640 : ℝ) * z ^ 14 + (91585686214798698819952 : ℝ) * z ^ 15 + (-4807856419148418713592 : ℝ) * z ^ 16 + (162787197252865256902960 : ℝ) * z ^ 17 + (-18480617613509632627488 : ℝ) * z ^ 18 + (226655370041768522413392 : ℝ) * z ^ 19 + (-43684207819708167728046 : ℝ) * z ^ 20 + (240284592776173617704728 : ℝ) * z ^ 21 + (-71601016307450090249168 : ℝ) * z ^ 22 + (175350232304065972355112 : ℝ) * z ^ 23 + (-84200762960334281135676 : ℝ) * z ^ 24 + (50512148336065972355112 : ℝ) * z ^ 25 + (-71601016307450090249168 : ℝ) * z ^ 26 + (-71810617143826382295272 : ℝ) * z ^ 27 + (-43684207819708167728046 : ℝ) * z ^ 28 + (-133454487558231477586608 : ℝ) * z ^ 29 + (-18480617613509632627488 : ℝ) * z ^ 30 + (-125300688827134743097040 : ℝ) * z ^ 31 + (-4807856419148418713592 : ℝ) * z ^ 32 + (-81267045433201301180048 : ℝ) * z ^ 33 + (-318390968639740524640 : ℝ) * z ^ 34 + (-38839032033640252659696 : ℝ) * z ^ 35 + (305544973141480152877 : ℝ) * z ^ 36 + (-13810793856629045429132 : ℝ) * z ^ 37 + (140509881510870422792 : ℝ) * z ^ 38 + (-3583025564507301213076 : ℝ) * z ^ 39 + (30203328614288290326 : ℝ) * z ^ 40 + (-644487559366851658548 : ℝ) * z ^ 41 + (3358734473053717512 : ℝ) * z ^ 42 + (-72120269045085235692 : ℝ) * z ^ 43 + (132074389752827265 : ℝ) * z ^ 44 + (-3792085942092000000 : ℝ) * z ^ 45 + (-3986432847000000 : ℝ) * z ^ 46 := by
  rw [pget_5_8]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_26_36 (z : ℝ) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 12) =
      ((-3986432847000000 : ℝ) * z ^ 2 + (3640522057908000000 : ℝ) * z ^ 3 + (132074389752827265 : ℝ) * z ^ 4 + (69099282954914764308 : ℝ) * z ^ 5 + (3358734473053717512 : ℝ) * z ^ 6 + (619055800633148341452 : ℝ) * z ^ 7 + (30203328614288290326 : ℝ) * z ^ 8 + (3477952035492698786924 : ℝ) * z ^ 9 + (140509881510870422792 : ℝ) * z ^ 10 + (13727018783370954570868 : ℝ) * z ^ 11 + (305544973141480152877 : ℝ) * z ^ 12 + (40385136638359747340304 : ℝ) * z ^ 13 + (-318390968639740524640 : ℝ) * z ^ 14 + (91585686214798698819952 : ℝ) * z ^ 15 + (-4807856419148418713592 : ℝ) * z ^ 16 + (162787197252865256902960 : ℝ) * z ^ 17 + (-18480617613509632627488 : ℝ) * z ^ 18 + (226655370041768522413392 : ℝ) * z ^ 19 + (-43684207819708167728046 : ℝ) * z ^ 20 + (240284592776173617704728 : ℝ) * z ^ 21 + (-71601016307450090249168 : ℝ) * z ^ 22 + (175350232304065972355112 : ℝ) * z ^ 23 + (-84200762960334281135676 : ℝ) * z ^ 24 + (50512148336065972355112 : ℝ) * z ^ 25 + (-71601016307450090249168 : ℝ) * z ^ 26 + (-71810617143826382295272 : ℝ) * z ^ 27 + (-43684207819708167728046 : ℝ) * z ^ 28 + (-133454487558231477586608 : ℝ) * z ^ 29 + (-18480617613509632627488 : ℝ) * z ^ 30 + (-125300688827134743097040 : ℝ) * z ^ 31 + (-4807856419148418713592 : ℝ) * z ^ 32 + (-81267045433201301180048 : ℝ) * z ^ 33 + (-318390968639740524640 : ℝ) * z ^ 34 + (-38839032033640252659696 : ℝ) * z ^ 35 + (305544973141480152877 : ℝ) * z ^ 36 + (-13810793856629045429132 : ℝ) * z ^ 37 + (140509881510870422792 : ℝ) * z ^ 38 + (-3583025564507301213076 : ℝ) * z ^ 39 + (30203328614288290326 : ℝ) * z ^ 40 + (-644487559366851658548 : ℝ) * z ^ 41 + (3358734473053717512 : ℝ) * z ^ 42 + (-72120269045085235692 : ℝ) * z ^ 43 + (132074389752827265 : ℝ) * z ^ 44 + (-3792085942092000000 : ℝ) * z ^ 45 + (-3986432847000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj1 : (Fin.natAdd 24 (12 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val = 8 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  unfold Q_of idxL
  rw [CPhysUnit557DenseRows02QSide275.Q_collapse z (Fin.natAdd 24 2) (Fin.natAdd 24 12) tabL denL 1 row26_mem_idxL1 hj1]
  change B557.pev (B557.pget (tabL 1) ((idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val) ((idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val)) z / denL 1 = _
  rw [row26_idxOf_idxL1, hqj]
  change B557.pev (B557.pget B557.P_g1 5 8) z / 9677875000000000 = _
  rw [pev_5_8 z]

theorem entry_26_36 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 12) =
      Pclear_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 12) := by
  have hj1 : (Fin.natAdd 24 (12 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val = 8 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have h1 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hA26 : A48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 12) = a1Val z 5 8 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1, hqj]
  have hA1 : A48_of z raw (Fin.castAdd 24 1) (Fin.natAdd 24 12) = a1Val z 0 8 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ h1.1 hj1, h1.2, hqj]
  have hB26 : B48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 12) = b1Val z 5 8 := by
    rw [B48_of_eq_b1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 12) = a1Val z 5 8 - a1Val z 0 8 := by
    rw [Lambda_mul_row26, hA26, hA1]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 12) =
      a1Val z 5 0 * a1Val z 0 8 + a1Val z 5 1 * a1Val z 1 8 +
      a1Val z 5 2 * a1Val z 2 8 + a1Val z 5 3 * a1Val z 3 8 +
      a1Val z 5 4 * a1Val z 4 8 + a1Val z 5 5 * a1Val z 5 8 +
      a1Val z 5 6 * a1Val z 6 8 + a1Val z 5 7 * a1Val z 7 8 +
      a1Val z 5 8 * a1Val z 8 8 + a1Val z 5 9 * a1Val z 9 8 := by
    have hm0 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm1 : (Fin.castAdd 24 (5 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (5 : Fin 24)).val = 1 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm2 : (Fin.castAdd 24 (10 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (10 : Fin 24)).val = 2 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm3 : (Fin.castAdd 24 (15 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (15 : Fin 24)).val = 3 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm4 : (Fin.castAdd 24 (20 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (20 : Fin 24)).val = 4 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm5 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 := ⟨row26_mem_idxL1, row26_idxOf_idxL1⟩
    have hm6 : (Fin.natAdd 24 (4 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val = 6 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm7 : (Fin.natAdd 24 (11 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val = 7 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm8 : (Fin.natAdd 24 (12 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val = 8 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm9 : (Fin.natAdd 24 (19 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val = 9 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    rw [A48_of_mul_row26 z raw hraw1 (A48_of z raw) (Fin.natAdd 24 12),
        A48_of_eq_a1Val z raw hraw1 _ _ hm0.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm1.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm2.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm3.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm4.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm5.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm6.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm7.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm8.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm9.1 hj1,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2, hm8.2, hm9.2]
  rw [Q_of_26_36 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN, CPhysUnit557ModeBlockCompression275.mode_square_ii,
    Lambda_ii_2, G2_row_2, rhoL_term4, rhoL_term5,
    hA26, hB26, hLA, A48_Lambda_row26_12 z raw hraw1, hAA,
    Matrix.one_apply, Fin.natAdd_inj]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a1Val_0_8, a1Val_1_8, a1Val_2_8, a1Val_3_8, a1Val_4_8, a1Val_5_0, a1Val_5_1, a1Val_5_2, a1Val_5_3, a1Val_5_4, a1Val_5_5, a1Val_5_6, a1Val_5_7, a1Val_5_8, a1Val_5_9, a1Val_6_8, a1Val_7_8, a1Val_8_8, a1Val_9_8, b1Val_5_8, αL, δL]
  ring

theorem pget_5_9 : B557.pget B557.P_g1 5 9 = (0 : ℤ) :: (0 : ℤ) :: (-1876501251000000 : ℤ) :: (7396983045318000000 : ℤ) :: (62174292837984030 : ℤ) :: (140509385604889888836 : ℤ) :: (1580053284979000304 : ℤ) :: (1257564588272956931292 : ℤ) :: (14206728012845671444 : ℤ) :: (7036263536911967714044 : ℤ) :: (66121907740133136624 : ℤ) :: (27517932225862838824996 : ℤ) :: (144106178057412715846 : ℤ) :: (79586404864613619038544 : ℤ) :: (-147665248769412025216 : ℤ) :: (175274059174278954990000 : ℤ) :: (-2255421797542239556880 : ℤ) :: (296891929481679243825264 : ℤ) :: (-8684256231607024481600 : ℤ) :: (382015589330688063915536 : ℤ) :: (-20548413609481668873828 : ℤ) :: (351717589577720900488888 : ℤ) :: (-33701351561315809760608 : ℤ) :: (177976329651327390382600 : ℤ) :: (-39640630343844965620232 : ℤ) :: (-71699838284672609617400 : ℤ) :: (-33701351561315809760608 : ℤ) :: (-272472830262279099511112 : ℤ) :: (-20548413609481668873828 : ℤ) :: (-338204125869311936084464 : ℤ) :: (-8684256231607024481600 : ℤ) :: (-279283842678320756174736 : ℤ) :: (-2255421797542239556880 : ℤ) :: (-170431404121721045010000 : ℤ) :: (-147665248769412025216 : ℤ) :: (-78861932479386380961456 : ℤ) :: (144106178057412715846 : ℤ) :: (-27557693054137161175004 : ℤ) :: (66121907740133136624 : ℤ) :: (-7085691663088032285956 : ℤ) :: (14206728012845671444 : ℤ) :: (-1269522131727043068708 : ℤ) :: (1580053284979000304 : ℤ) :: (-141929718395110111164 : ℤ) :: (62174292837984030 : ℤ) :: (-7468232954682000000 : ℤ) :: (-1876501251000000 : ℤ) :: (0 : ℤ) :: (0 : ℤ) :: [] := by decide

theorem pev_5_9 (z : ℝ) :
    B557.pev (B557.pget B557.P_g1 5 9) z = (-1876501251000000 : ℝ) * z ^ 2 + (7396983045318000000 : ℝ) * z ^ 3 + (62174292837984030 : ℝ) * z ^ 4 + (140509385604889888836 : ℝ) * z ^ 5 + (1580053284979000304 : ℝ) * z ^ 6 + (1257564588272956931292 : ℝ) * z ^ 7 + (14206728012845671444 : ℝ) * z ^ 8 + (7036263536911967714044 : ℝ) * z ^ 9 + (66121907740133136624 : ℝ) * z ^ 10 + (27517932225862838824996 : ℝ) * z ^ 11 + (144106178057412715846 : ℝ) * z ^ 12 + (79586404864613619038544 : ℝ) * z ^ 13 + (-147665248769412025216 : ℝ) * z ^ 14 + (175274059174278954990000 : ℝ) * z ^ 15 + (-2255421797542239556880 : ℝ) * z ^ 16 + (296891929481679243825264 : ℝ) * z ^ 17 + (-8684256231607024481600 : ℝ) * z ^ 18 + (382015589330688063915536 : ℝ) * z ^ 19 + (-20548413609481668873828 : ℝ) * z ^ 20 + (351717589577720900488888 : ℝ) * z ^ 21 + (-33701351561315809760608 : ℝ) * z ^ 22 + (177976329651327390382600 : ℝ) * z ^ 23 + (-39640630343844965620232 : ℝ) * z ^ 24 + (-71699838284672609617400 : ℝ) * z ^ 25 + (-33701351561315809760608 : ℝ) * z ^ 26 + (-272472830262279099511112 : ℝ) * z ^ 27 + (-20548413609481668873828 : ℝ) * z ^ 28 + (-338204125869311936084464 : ℝ) * z ^ 29 + (-8684256231607024481600 : ℝ) * z ^ 30 + (-279283842678320756174736 : ℝ) * z ^ 31 + (-2255421797542239556880 : ℝ) * z ^ 32 + (-170431404121721045010000 : ℝ) * z ^ 33 + (-147665248769412025216 : ℝ) * z ^ 34 + (-78861932479386380961456 : ℝ) * z ^ 35 + (144106178057412715846 : ℝ) * z ^ 36 + (-27557693054137161175004 : ℝ) * z ^ 37 + (66121907740133136624 : ℝ) * z ^ 38 + (-7085691663088032285956 : ℝ) * z ^ 39 + (14206728012845671444 : ℝ) * z ^ 40 + (-1269522131727043068708 : ℝ) * z ^ 41 + (1580053284979000304 : ℝ) * z ^ 42 + (-141929718395110111164 : ℝ) * z ^ 43 + (62174292837984030 : ℝ) * z ^ 44 + (-7468232954682000000 : ℝ) * z ^ 45 + (-1876501251000000 : ℝ) * z ^ 46 := by
  rw [pget_5_9]
  simp only [B557.pev_cons, B557.pev_nil, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring

theorem Q_of_26_43 (z : ℝ) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 19) =
      ((-1876501251000000 : ℝ) * z ^ 2 + (7396983045318000000 : ℝ) * z ^ 3 + (62174292837984030 : ℝ) * z ^ 4 + (140509385604889888836 : ℝ) * z ^ 5 + (1580053284979000304 : ℝ) * z ^ 6 + (1257564588272956931292 : ℝ) * z ^ 7 + (14206728012845671444 : ℝ) * z ^ 8 + (7036263536911967714044 : ℝ) * z ^ 9 + (66121907740133136624 : ℝ) * z ^ 10 + (27517932225862838824996 : ℝ) * z ^ 11 + (144106178057412715846 : ℝ) * z ^ 12 + (79586404864613619038544 : ℝ) * z ^ 13 + (-147665248769412025216 : ℝ) * z ^ 14 + (175274059174278954990000 : ℝ) * z ^ 15 + (-2255421797542239556880 : ℝ) * z ^ 16 + (296891929481679243825264 : ℝ) * z ^ 17 + (-8684256231607024481600 : ℝ) * z ^ 18 + (382015589330688063915536 : ℝ) * z ^ 19 + (-20548413609481668873828 : ℝ) * z ^ 20 + (351717589577720900488888 : ℝ) * z ^ 21 + (-33701351561315809760608 : ℝ) * z ^ 22 + (177976329651327390382600 : ℝ) * z ^ 23 + (-39640630343844965620232 : ℝ) * z ^ 24 + (-71699838284672609617400 : ℝ) * z ^ 25 + (-33701351561315809760608 : ℝ) * z ^ 26 + (-272472830262279099511112 : ℝ) * z ^ 27 + (-20548413609481668873828 : ℝ) * z ^ 28 + (-338204125869311936084464 : ℝ) * z ^ 29 + (-8684256231607024481600 : ℝ) * z ^ 30 + (-279283842678320756174736 : ℝ) * z ^ 31 + (-2255421797542239556880 : ℝ) * z ^ 32 + (-170431404121721045010000 : ℝ) * z ^ 33 + (-147665248769412025216 : ℝ) * z ^ 34 + (-78861932479386380961456 : ℝ) * z ^ 35 + (144106178057412715846 : ℝ) * z ^ 36 + (-27557693054137161175004 : ℝ) * z ^ 37 + (66121907740133136624 : ℝ) * z ^ 38 + (-7085691663088032285956 : ℝ) * z ^ 39 + (14206728012845671444 : ℝ) * z ^ 40 + (-1269522131727043068708 : ℝ) * z ^ 41 + (1580053284979000304 : ℝ) * z ^ 42 + (-141929718395110111164 : ℝ) * z ^ 43 + (62174292837984030 : ℝ) * z ^ 44 + (-7468232954682000000 : ℝ) * z ^ 45 + (-1876501251000000 : ℝ) * z ^ 46) / 9677875000000000 := by
  have hj1 : (Fin.natAdd 24 (19 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val = 9 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  unfold Q_of idxL
  rw [CPhysUnit557DenseRows02QSide275.Q_collapse z (Fin.natAdd 24 2) (Fin.natAdd 24 19) tabL denL 1 row26_mem_idxL1 hj1]
  change B557.pev (B557.pget (tabL 1) ((idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val) ((idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val)) z / denL 1 = _
  rw [row26_idxOf_idxL1, hqj]
  change B557.pev (B557.pget B557.P_g1 5 9) z / 9677875000000000 = _
  rw [pev_5_9 z]

theorem entry_26_43 (z : ℝ) (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    Q_of z (Fin.natAdd 24 2) (Fin.natAdd 24 19) =
      Pclear_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 19) := by
  have hj1 : (Fin.natAdd 24 (19 : Fin 24)).val ∈ idxL 1 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hqj : (idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val = 9 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have h1 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by
    unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
  have hA26 : A48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 19) = a1Val z 5 9 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1, hqj]
  have hA1 : A48_of z raw (Fin.castAdd 24 1) (Fin.natAdd 24 19) = a1Val z 0 9 := by
    rw [A48_of_eq_a1Val z raw hraw1 _ _ h1.1 hj1, h1.2, hqj]
  have hB26 : B48_of z raw (Fin.natAdd 24 2) (Fin.natAdd 24 19) = b1Val z 5 9 := by
    rw [B48_of_eq_b1Val z raw hraw1 _ _ row26_mem_idxL1 hj1, row26_idxOf_idxL1, hqj]
  have hLA : (ΛL * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 19) = a1Val z 5 9 - a1Val z 0 9 := by
    rw [Lambda_mul_row26, hA26, hA1]
  have hAA : (A48_of z raw * A48_of z raw) (Fin.natAdd 24 2) (Fin.natAdd 24 19) =
      a1Val z 5 0 * a1Val z 0 9 + a1Val z 5 1 * a1Val z 1 9 +
      a1Val z 5 2 * a1Val z 2 9 + a1Val z 5 3 * a1Val z 3 9 +
      a1Val z 5 4 * a1Val z 4 9 + a1Val z 5 5 * a1Val z 5 9 +
      a1Val z 5 6 * a1Val z 6 9 + a1Val z 5 7 * a1Val z 7 9 +
      a1Val z 5 8 * a1Val z 8 9 + a1Val z 5 9 * a1Val z 9 9 := by
    have hm0 : (Fin.castAdd 24 (1 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (1 : Fin 24)).val = 0 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm1 : (Fin.castAdd 24 (5 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (5 : Fin 24)).val = 1 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm2 : (Fin.castAdd 24 (10 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (10 : Fin 24)).val = 2 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm3 : (Fin.castAdd 24 (15 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (15 : Fin 24)).val = 3 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm4 : (Fin.castAdd 24 (20 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.castAdd 24 (20 : Fin 24)).val = 4 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm5 : (Fin.natAdd 24 (2 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (2 : Fin 24)).val = 5 := ⟨row26_mem_idxL1, row26_idxOf_idxL1⟩
    have hm6 : (Fin.natAdd 24 (4 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (4 : Fin 24)).val = 6 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm7 : (Fin.natAdd 24 (11 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (11 : Fin 24)).val = 7 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm8 : (Fin.natAdd 24 (12 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (12 : Fin 24)).val = 8 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    have hm9 : (Fin.natAdd 24 (19 : Fin 24)).val ∈ idxL 1 ∧ (idxL 1).idxOf (Fin.natAdd 24 (19 : Fin 24)).val = 9 := by unfold idxL CPhysUnit557DenseRows02QSide275.idxL; decide
    rw [A48_of_mul_row26 z raw hraw1 (A48_of z raw) (Fin.natAdd 24 19),
        A48_of_eq_a1Val z raw hraw1 _ _ hm0.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm1.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm2.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm3.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm4.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm5.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm6.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm7.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm8.1 hj1,
        A48_of_eq_a1Val z raw hraw1 _ _ hm9.1 hj1,
        hm0.2, hm1.2, hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2, hm8.2, hm9.2]
  rw [Q_of_26_43 z]
  unfold Pclear_of
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    rhoL_litN, CPhysUnit557ModeBlockCompression275.mode_square_ii,
    Lambda_ii_2, G2_row_2, rhoL_term4, rhoL_term5,
    hA26, hB26, hLA, A48_Lambda_row26_19 z raw hraw1, hAA,
    Matrix.one_apply, Fin.natAdd_inj]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  simp only [a1Val_0_9, a1Val_1_9, a1Val_2_9, a1Val_3_9, a1Val_4_9, a1Val_5_0, a1Val_5_1, a1Val_5_2, a1Val_5_3, a1Val_5_4, a1Val_5_5, a1Val_5_6, a1Val_5_7, a1Val_5_8, a1Val_5_9, a1Val_6_9, a1Val_7_9, a1Val_8_9, a1Val_9_9, b1Val_5_9, αL, δL]
  ring

theorem diagonal_26_26_at_zero (raw : Fin 8 → List (List (List ℚ))) (hraw1 : raw 1 = raw1L) :
    Q_of 0 (Fin.natAdd 24 2) (Fin.natAdd 24 2) = 11268 / 557 ∧
    Pclear_of 0 raw (Fin.natAdd 24 2) (Fin.natAdd 24 2) = 11268 / 557 := by
  have hQ : Q_of 0 (Fin.natAdd 24 2) (Fin.natAdd 24 2) = 11268 / 557 := by
    rw [Q_of_26_26 0]
    norm_num
  refine ⟨hQ, ?_⟩
  rw [← entry_26_26 0 raw hraw1, hQ]

theorem literal_unit557_row02_ii_entries
    (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 26)
    (hj : j.val ∈ ([26, 28, 35, 36, 43] : List ℕ)) :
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
  intro idx raw Cj α δ Λ Gc rho d b k e A48 B48 Pclear idx2 tab den Q _hg
  have hraw1 : raw 1 = raw1L := rfl
  have hi_eq : i = Fin.natAdd 24 (2 : Fin 24) := Fin.ext (by rw [hi]; rfl)
  rw [hi_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with hj26 | hj28 | hj35 | hj36 | hj43
  · have hj_eq : j = Fin.natAdd 24 (2 : Fin 24) := Fin.ext (by rw [hj26]; rfl)
    rw [hj_eq]; exact entry_26_26 z raw hraw1
  · have hj_eq : j = Fin.natAdd 24 (4 : Fin 24) := Fin.ext (by rw [hj28]; rfl)
    rw [hj_eq]; exact entry_26_28 z raw hraw1
  · have hj_eq : j = Fin.natAdd 24 (11 : Fin 24) := Fin.ext (by rw [hj35]; rfl)
    rw [hj_eq]; exact entry_26_35 z raw hraw1
  · have hj_eq : j = Fin.natAdd 24 (12 : Fin 24) := Fin.ext (by rw [hj36]; rfl)
    rw [hj_eq]; exact entry_26_36 z raw hraw1
  · have hj_eq : j = Fin.natAdd 24 (19 : Fin 24) := Fin.ext (by rw [hj43]; rfl)
    rw [hj_eq]; exact entry_26_43 z raw hraw1
end CPhysUnit557Row02IIPolynomial307
