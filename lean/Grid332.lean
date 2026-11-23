import Consumer329
import Cell312Direct
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace HRKMesh332
open MeasureTheory Set HRKFiniteRank314

theorem L_pos (R : ℝ) (hR : 0 ≤ R) : 0 < L R := by
  unfold L
  linarith

theorem ell_pos (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N) :
    0 < ell R N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  exact div_pos (mul_pos (by norm_num) (L_pos R hR)) hNr

theorem ell_mul_N (R : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ell R N * (N : ℝ) = 2 * L R := by
  have hNr : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hN))
  exact div_mul_cancel₀ _ hNr

/-- Strict coordinates, including the radial rim exclusion in the literal Uset. -/
theorem uset_coordinates (R : ℝ) (z : SP) (hz : z ∈ KWEnergyRestrict170.Uset R)
    (a : Fin 3) : -L R < z a ∧ z a < L R := by
  have hs : Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) < L R := hz.1
  have hcoord : z a ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    fin_cases a
    · change z 0 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
      nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
    · change z 1 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)]
    · change z 2 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  exact abs_lt.mp ((Real.abs_le_sqrt hcoord).trans_lt hs)

/-- The floor index uses the original mesh, not a truncated cell. -/
theorem axis_cover (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (x : ℝ) (hx : -L R ≤ x ∧ x < L R) :
    ∃ j : Fin N, -L R + (j : ℝ) * ell R N ≤ x ∧
      x < -L R + (j : ℝ) * ell R N + ell R N := by
  have he := ell_pos R hR N hN
  have hm := ell_mul_N R N hN
  let q : ℝ := (x + L R) / ell R N
  have hq : 0 ≤ q := div_nonneg (by linarith [hx.1]) he.le
  have hqN : q < (N : ℝ) := by
    apply (div_lt_iff₀ he).mpr
    nlinarith [hx.2]
  let j : Fin N := ⟨Nat.floor q, (Nat.floor_lt hq).mpr hqN⟩
  refine ⟨j, ?_, ?_⟩
  · have hj := mul_le_mul_of_nonneg_right (Nat.floor_le hq) he.le
    have hqe : q * ell R N = x + L R := div_mul_cancel₀ _ he.ne'
    change -L R + (Nat.floor q : ℝ) * ell R N ≤ x
    nlinarith
  · have hj := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) he
    have hqe : q * ell R N = x + L R := div_mul_cancel₀ _ he.ne'
    change x < -L R + (Nat.floor q : ℝ) * ell R N + ell R N
    nlinarith

theorem grid_covers_uset (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N) :
    KWEnergyRestrict170.Uset R ⊆ ⋃ k : Grid N, halfOpenCell R N k := by
  classical
  intro z hz
  have ha (a : Fin 3) := axis_cover R hR N hN (z a)
    ⟨(uset_coordinates R z hz a).1.le, (uset_coordinates R z hz a).2⟩
  choose k hk using ha
  apply Set.mem_iUnion.mpr
  refine ⟨k, ?_⟩
  exact fun a _ => hk a

/-- Two overlapping half-open cells have the same index, including grid faces. -/
theorem cell_index_unique (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (k j : Grid N) (z : SP) (hk : z ∈ halfOpenCell R N k)
    (hj : z ∈ halfOpenCell R N j) : k = j := by
  have he := ell_pos R hR N hN
  funext a
  apply Fin.ext
  apply le_antisymm
  · by_contra hn
    have hnat : (j a).val + 1 ≤ (k a).val := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
    have hreal : (j a : ℝ) + 1 ≤ (k a : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hreal he.le
    have hk' := hk a (Set.mem_univ a)
    have hj' := hj a (Set.mem_univ a)
    change -L R + (k a : ℝ) * ell R N ≤ z a ∧ _ at hk'
    change _ ∧ z a < -L R + (j a : ℝ) * ell R N + ell R N at hj'
    nlinarith [hk'.1, hj'.2]
  · by_contra hn
    have hnat : (k a).val + 1 ≤ (j a).val := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
    have hreal : (k a : ℝ) + 1 ≤ (j a : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hreal he.le
    have hk' := hk a (Set.mem_univ a)
    have hj' := hj a (Set.mem_univ a)
    change _ ∧ z a < -L R + (k a : ℝ) * ell R N + ell R N at hk'
    change -L R + (j a : ℝ) * ell R N ≤ z a ∧ _ at hj'
    nlinarith [hk'.2, hj'.1]

theorem grid_pairwise_disjoint (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N) :
    Pairwise (fun k j : Grid N => Disjoint (halfOpenCell R N k) (halfOpenCell R N j)) := by
  intro k j hkj
  rw [Set.disjoint_left]
  intro z hk hj
  exact hkj (cell_index_unique R hR N hN k j z hk hj)

/-- Product Lebesgue null-face transfer, not pointwise set equality. -/
theorem halfOpenCell_ae_closedCell (R : ℝ) (N : ℕ) (k : Grid N) :
    halfOpenCell R N k =ᵐ[volume] closedCell R N k :=
  MeasureTheory.Measure.pi_Ico_ae_eq_pi_Icc

theorem halfOpen_integral_eq_closed (R : ℝ) (N : ℕ) (k : Grid N) (g : SP → ℝ) :
    (∫ z in halfOpenCell R N k, g z) = (∫ z in closedCell R N k, g z) :=
  setIntegral_congr_set (halfOpenCell_ae_closedCell R N k)

/-- Accepted full-cube RK-A transported across null faces on the original mesh. -/
theorem cell_poincare_halfOpen (R : ℝ) (hR : 0 ≤ R) (N : ℕ) (hN : 1 ≤ N)
    (w : SP → F) (hw : ContDiff ℝ 1 w) (k : Grid N) :
    (∫ z in halfOpenCell R N k, ‖w z - mean R N w k‖ ^ 2) ≤
      3 * ell R N ^ 2 * ∫ z in halfOpenCell R N k,
        ∑ a : Fin 3, ∑ i : S,
          (KWA3StaticSlices.spatialCoordDeriv (fun q => w q i) z a) ^ 2 := by
  rw [halfOpen_integral_eq_closed, halfOpen_integral_eq_closed]
  exact HRKCell312.rkA_cell_poincare_literal w hw (corner R N k) (ell R N)
    (ell_pos R hR N hN)

end HRKMesh332
