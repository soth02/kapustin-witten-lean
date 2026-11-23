/-
Branch actual-density-jet-009 -- the UNIVERSAL unsimplified signed jet expansion.
Abstract matrices A D C G; ONLY the two Gram hypotheses are used.  No symmetry of
B, no skewness of X or Z is assumed or proved here: `Z - Zᵀ` stays unsimplified.
-/
import ActualRows009

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWJet009

open Finset

/-! ### Abstract finite-dimensional vocabulary (INTERFACES.md notation). -/

/-- `(M x)_i = ∑_j M_ij x_j`. -/
noncomputable def apv009 (M : Fin 24 → Fin 24 → ℝ) (x : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun i => ∑ j : Fin 24, M i j * x j

/-- `Q(x,M,y) = ∑_i ∑_j x_i M_ij y_j`. -/
noncomputable def Q009 (x : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ) (y : Fin 24 → ℝ) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24, x i * M i j * y j

/-- `mass(u,v) = ∑ u_i² + ∑ v_i²`. -/
noncomputable def mass009 (u v : Fin 24 → ℝ) : ℝ :=
  (∑ i : Fin 24, u i ^ 2) + (∑ i : Fin 24, v i ^ 2)

/-- `Mᵀ`. -/
def tr009 (M : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ := fun i j => M j i

/-- `(Mᵀ N)_ij = ∑_k M_ki N_kj`. -/
noncomputable def tp009 (M N : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ :=
  fun i j => ∑ k : Fin 24, M k i * N k j

/-- `(M N)_ij = ∑_k M_ik N_kj`. -/
noncomputable def cp009 (M N : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ :=
  fun i j => ∑ k : Fin 24, M i k * N k j

/-- `M - N`. -/
def subm009 (M N : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ := fun i j => M i j - N i j

/-! ### The five derived blocks, written exactly as `PhysicalData096` writes them. -/

noncomputable def BM009 (A D G : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ :=
  fun i j => tp009 A D i j + (1 / 2) * tp009 A (tr009 G) i j

noncomputable def HM009 (D G : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ :=
  fun i j => tp009 D D i j + (1 / 2) * (cp009 G D i j + tr009 (cp009 G D) i j)

noncomputable def XM009 (A C : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ := tp009 A C
noncomputable def YM009 (D C : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ := tp009 D C
noncomputable def ZM009 (C G : Fin 24 → Fin 24 → ℝ) : Fin 24 → Fin 24 → ℝ := cp009 G C

theorem BM009_eq (A D G : Fin 24 → Fin 24 → ℝ) : BM009 A D G
    = fun i j => tp009 A D i j + (1 / 2) * tp009 A (tr009 G) i j := rfl
theorem HM009_eq (D G : Fin 24 → Fin 24 → ℝ) : HM009 D G
    = fun i j => tp009 D D i j + (1 / 2) * (cp009 G D i j + tr009 (cp009 G D) i j) := rfl
theorem XM009_eq (A C : Fin 24 → Fin 24 → ℝ) : XM009 A C = tp009 A C := rfl
theorem YM009_eq (D C : Fin 24 → Fin 24 → ℝ) : YM009 D C = tp009 D C := rfl
theorem ZM009_eq (C G : Fin 24 → Fin 24 → ℝ) : ZM009 C G = cp009 G C := rfl
theorem subm009_eq (M N : Fin 24 → Fin 24 → ℝ) : subm009 M N
    = fun i j => M i j - N i j := rfl

/-! ### The abstract signed density, mirroring `density090`. -/

noncomputable def avM009 (n : ℝ) (A D C : Fin 24 → Fin 24 → ℝ)
    (u v ud : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun i => apv009 A ud i + apv009 D u i - n * apv009 C v i

noncomputable def bvM009 (n : ℝ) (A D C : Fin 24 → Fin 24 → ℝ)
    (u v vd : Fin 24 → ℝ) : Fin 24 → ℝ :=
  fun i => apv009 A vd i + apv009 D v i + n * apv009 C u i

theorem avM009_eq (n : ℝ) (A D C : Fin 24 → Fin 24 → ℝ) (u v ud : Fin 24 → ℝ) :
    avM009 n A D C u v ud = fun i => apv009 A ud i + apv009 D u i - n * apv009 C v i := rfl

theorem bvM009_eq (n : ℝ) (A D C : Fin 24 → Fin 24 → ℝ) (u v vd : Fin 24 → ℝ) :
    bvM009 n A D C u v vd = fun i => apv009 A vd i + apv009 D v i + n * apv009 C u i := rfl

noncomputable def densM009 (n : ℝ) (A D C G : Fin 24 → Fin 24 → ℝ)
    (u v ud vd : Fin 24 → ℝ) : ℝ :=
  (∑ i : Fin 24, avM009 n A D C u v ud i ^ 2)
  + (∑ i : Fin 24, bvM009 n A D C u v vd i ^ 2)
  + (∑ i : Fin 24, u i * apv009 G (avM009 n A D C u v ud) i)
  + (∑ i : Fin 24, v i * apv009 G (bvM009 n A D C u v vd) i)

/-! ### Workhorse finite-sum lemmas. -/

theorem sum_sq009 (x : Fin 24 → ℝ) : (∑ i : Fin 24, x i * x i) = ∑ i : Fin 24, x i ^ 2 := by
  simp only [sum24_009]; ring

theorem sqexpM009 (n : ℝ) (a b c : Fin 24 → ℝ) :
    (∑ k : Fin 24, (a k + b k - n * c k) ^ 2)
      = (∑ k : Fin 24, a k * a k) + (∑ k : Fin 24, b k * b k)
        + n ^ 2 * (∑ k : Fin 24, c k * c k)
        + 2 * (∑ k : Fin 24, a k * b k) - 2 * n * (∑ k : Fin 24, a k * c k)
        - 2 * n * (∑ k : Fin 24, b k * c k) := by
  simp only [sum24_009]; ring

theorem sqexpP009 (n : ℝ) (a b c : Fin 24 → ℝ) :
    (∑ k : Fin 24, (a k + b k + n * c k) ^ 2)
      = (∑ k : Fin 24, a k * a k) + (∑ k : Fin 24, b k * b k)
        + n ^ 2 * (∑ k : Fin 24, c k * c k)
        + 2 * (∑ k : Fin 24, a k * b k) + 2 * n * (∑ k : Fin 24, a k * c k)
        + 2 * n * (∑ k : Fin 24, b k * c k) := by
  simp only [sum24_009]; ring

theorem sum3comm009 (F : Fin 24 → Fin 24 → Fin 24 → ℝ) :
    (∑ k : Fin 24, ∑ i : Fin 24, ∑ j : Fin 24, F k i j)
      = ∑ i : Fin 24, ∑ j : Fin 24, ∑ k : Fin 24, F k i j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

theorem sum3comm2_009 (F : Fin 24 → Fin 24 → Fin 24 → ℝ) :
    (∑ k : Fin 24, ∑ i : Fin 24, ∑ j : Fin 24, F k i j)
      = ∑ j : Fin 24, ∑ i : Fin 24, ∑ k : Fin 24, F k i j := by
  rw [sum3comm009, Finset.sum_comm]

theorem dotap009 (M N : Fin 24 → Fin 24 → ℝ) (x y : Fin 24 → ℝ) :
    (∑ k : Fin 24, apv009 M x k * apv009 N y k) = Q009 x (tp009 M N) y := by
  have step1 : ∀ k : Fin 24, apv009 M x k * apv009 N y k
      = ∑ i : Fin 24, ∑ j : Fin 24, (M k i * x i) * (N k j * y j) := by
    intro k
    simp only [apv009]
    rw [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => step1 k), sum3comm009]
  simp only [Q009, tp009, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => by ring)))

theorem pairap009 (G : Fin 24 → Fin 24 → ℝ) (x z : Fin 24 → ℝ) :
    (∑ i : Fin 24, x i * apv009 G z i) = Q009 x G z := by
  simp only [Q009, apv009, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Qap009 (x y : Fin 24 → ℝ) (G M : Fin 24 → Fin 24 → ℝ) :
    Q009 x G (apv009 M y) = Q009 x (cp009 G M) y := by
  simp only [Q009, cp009, apv009, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Qtr009 (x : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ) :
    Q009 x (tr009 M) x = Q009 x M x := by
  simp only [Q009, tr009]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Qswap009 (x y : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ) :
    Q009 x M y = Q009 y (tr009 M) x := by
  simp only [Q009, tr009]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Qadd009 (x y : Fin 24 → ℝ) (M N : Fin 24 → Fin 24 → ℝ) :
    Q009 x (fun i j => M i j + N i j) y = Q009 x M y + Q009 x N y := by
  simp only [Q009]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem Qsub009 (x y : Fin 24 → ℝ) (M N : Fin 24 → Fin 24 → ℝ) :
    Q009 x (fun i j => M i j - N i j) y = Q009 x M y - Q009 x N y := by
  simp only [Q009]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem Qsmul009 (x y : Fin 24 → ℝ) (a : ℝ) (M : Fin 24 → Fin 24 → ℝ) :
    Q009 x (fun i j => a * M i j) y = a * Q009 x M y := by
  simp only [Q009, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Qvec3_sub009 (x : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ)
    (p q r : Fin 24 → ℝ) (n : ℝ) :
    Q009 x M (fun i => p i + q i - n * r i) = Q009 x M p + Q009 x M q - n * Q009 x M r := by
  simp only [Q009, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem Qvec3_add009 (x : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ)
    (p q r : Fin 24 → ℝ) (n : ℝ) :
    Q009 x M (fun i => p i + q i + n * r i) = Q009 x M p + Q009 x M q + n * Q009 x M r := by
  simp only [Q009, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem tp_tr_cp009 (A G : Fin 24 → Fin 24 → ℝ) : tr009 (cp009 G A) = tp009 A (tr009 G) := by
  funext i j
  simp only [tr009, cp009, tp009]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem Qgram009 (P : ℝ) (M : Fin 24 → Fin 24 → ℝ) (x y : Fin 24 → ℝ)
    (hM : ∀ i j : Fin 24, M i j = if i = j then P else 0) :
    Q009 x M y = P * ∑ i : Fin 24, x i * y i := by
  simp only [Q009]
  have key : ∀ i : Fin 24, (∑ j : Fin 24, x i * M i j * y j) = P * (x i * y i) := by
    intro i
    have ht : ∀ j : Fin 24, x i * M i j * y j = if i = j then P * (x i * y i) else 0 := by
      intro j; rw [hM i j]; by_cases hij : i = j <;> simp [hij] <;> ring
    rw [Finset.sum_congr rfl (fun j _ => ht j), Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum]

/-! ### The universal unsimplified signed jet expansion. -/

theorem universal_jet009 (n P : ℝ) (A D C G : Fin 24 → Fin 24 → ℝ)
    (hA : ∀ i j : Fin 24, (∑ k : Fin 24, A k i * A k j) = if i = j then P else 0)
    (hC : ∀ i j : Fin 24, (∑ k : Fin 24, C k i * C k j) = if i = j then 1 / P else 0)
    (u v ud vd : Fin 24 → ℝ) :
    densM009 n A D C G u v ud vd
      = P * ((∑ i : Fin 24, ud i ^ 2) + (∑ i : Fin 24, vd i ^ 2))
        + Q009 u (HM009 D G) u + Q009 v (HM009 D G) v
        + n ^ 2 / P * mass009 u v
        + 2 * n * Q009 v (subm009 (YM009 D C) (tr009 (YM009 D C))) u
        + n * Q009 v (subm009 (ZM009 C G) (tr009 (ZM009 C G))) u
        + 2 * Q009 ud (BM009 A D G) u + 2 * Q009 vd (BM009 A D G) v
        + 2 * n * (Q009 vd (XM009 A C) u - Q009 ud (XM009 A C) v) := by
  have hgA : ∀ x y : Fin 24 → ℝ, Q009 x (tp009 A A) y = P * ∑ i : Fin 24, x i * y i :=
    fun x y => Qgram009 P (tp009 A A) x y (fun i j => hA i j)
  have hgC : ∀ x y : Fin 24 → ℝ, Q009 x (tp009 C C) y = 1 / P * ∑ i : Fin 24, x i * y i :=
    fun x y => Qgram009 (1 / P) (tp009 C C) x y (fun i j => hC i j)
  have hL : densM009 n A D C G u v ud vd
      = (Q009 ud (tp009 A A) ud + Q009 u (tp009 D D) u + n ^ 2 * Q009 v (tp009 C C) v
          + 2 * Q009 ud (tp009 A D) u - 2 * n * Q009 ud (tp009 A C) v
          - 2 * n * Q009 u (tp009 D C) v)
        + (Q009 vd (tp009 A A) vd + Q009 v (tp009 D D) v + n ^ 2 * Q009 u (tp009 C C) u
          + 2 * Q009 vd (tp009 A D) v + 2 * n * Q009 vd (tp009 A C) u
          + 2 * n * Q009 v (tp009 D C) u)
        + (Q009 u (cp009 G A) ud + Q009 u (cp009 G D) u - n * Q009 u (cp009 G C) v)
        + (Q009 v (cp009 G A) vd + Q009 v (cp009 G D) v + n * Q009 v (cp009 G C) u) := by
    simp only [densM009, avM009_eq, bvM009_eq]
    rw [sqexpM009, sqexpP009]
    simp only [dotap009]
    rw [pairap009, pairap009]
    try simp only [Qvec3_sub009, Qvec3_add009, Qap009]
    try ring
  have hH : ∀ x : Fin 24 → ℝ,
      Q009 x (HM009 D G) x = Q009 x (tp009 D D) x + Q009 x (cp009 G D) x := by
    intro x; rw [HM009_eq, Qadd009, Qsmul009, Qadd009, Qtr009]; ring
  have hB : ∀ x y : Fin 24 → ℝ,
      Q009 x (BM009 A D G) y
        = Q009 x (tp009 A D) y + 1 / 2 * Q009 x (tp009 A (tr009 G)) y := by
    intro x y; rw [BM009_eq, Qadd009, Qsmul009]
  have hYs : Q009 v (subm009 (YM009 D C) (tr009 (YM009 D C))) u
      = Q009 v (tp009 D C) u - Q009 u (tp009 D C) v := by
    rw [YM009_eq, subm009_eq, Qsub009, ← Qswap009]
  have hZs : Q009 v (subm009 (ZM009 C G) (tr009 (ZM009 C G))) u
      = Q009 v (cp009 G C) u - Q009 u (cp009 G C) v := by
    rw [ZM009_eq, subm009_eq, Qsub009, ← Qswap009]
  have hGA : Q009 u (cp009 G A) ud = Q009 ud (tp009 A (tr009 G)) u := by
    rw [Qswap009, tp_tr_cp009]
  have hGA' : Q009 v (cp009 G A) vd = Q009 vd (tp009 A (tr009 G)) v := by
    rw [Qswap009, tp_tr_cp009]
  rw [hL, hH u, hH v, hB ud u, hB vd v, hYs, hZs, hGA, hGA']
  rw [hgA ud ud, hgA vd vd, hgC v v, hgC u u]
  rw [XM009_eq]
  rw [mass009]
  rw [sum_sq009, sum_sq009]
  ring

end KWJet009
