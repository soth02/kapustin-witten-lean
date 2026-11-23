/-
Branch actual-b-current-007, module 2/2: the ACTUAL separate quadratic boundary
current `JB` of the density identity, at BOTH endpoints.

Consumer: B5/N12 compact-to-full density passage -- removal of the term
`[u^T B096 u + v^T B096 v]`, independently of the X-current and of the scalar
Picone boundary.

Suppliers actually used (nothing else is assumed):
  * `KWDiagAll098.B096_eq_Btab097` (accepted 098, lane A) on `0 < h < 1`;
  * `KWHighJoin093.high_mode_actual_admission093` (accepted 093) -- its
    `ClassT093` collar clause and its coordinatewise pole limits;
  * `KWBEntry007.btab_entry_bound007` (this branch, module 1).
There is NO assumed coefficient equality, NO generic boundedness hypothesis and
NO `ClassT093` premise in the final statement: 093 discharges it from the six
ORIGINAL hypotheses `n p hp r hr hn hm`.
-/
import BEntryBound007
import DiagonalProducts098
import HighJoin093

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWBCurrent007

open Set Filter Topology
open KWInteger084 KWData086 KWPhysK2096 KWSparse097 KWHigh093

/-- **Finite entry bound for the ACTUAL `B096` on `Ioo (1/2) 1`.** -/
theorem B096_entry_bound007 {h : ℝ} (hh : (1 : ℝ) / 2 < h) (hh1 : h < 1) (i j : Fin 24) :
    |B096 h i j| ≤ 6 := by
  have h0 : (0 : ℝ) < h := by linarith
  rw [KWDiagAll098.B096_eq_Btab097 h0 hh1 i j]
  exact KWBEntry007.btab_entry_bound007 hh hh1 i j

/-- The proved existential form demanded by the frozen primary event. -/
theorem B096_entry_bound_exists007 :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Set.Ioo ((1 : ℝ) / 2) 1, ∀ i j : Fin 24, |B096 h i j| ≤ M :=
  ⟨6, by norm_num, fun _ hh i j => B096_entry_bound007 hh.1 hh.2 i j⟩

/-- **The separate quadratic boundary current** of the density identity. -/
def JB007 (p : Pair084) (r h : ℝ) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24,
    (uMer086 p r h i * B096 h i j * uMer086 p r h j
      + vMer086 p r h i * B096 h i j * vMer086 p r h j)

/-- `Ioo (1/2) 1` is a neighbourhood of `1` inside `Iio 1`. -/
theorem ioo_mem007 : Set.Ioo ((1 : ℝ) / 2) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
  Ioo_mem_nhdsWithin_Iio (by norm_num)

/-- **Left-pole endpoint.**  Every summand, hence `JB`, tends to `0`. -/
theorem JB_tendsto007 {n : ℤ} {p : Pair084} {r : ℝ} (hclass : ClassT093 n p r) :
    Tendsto (fun h : ℝ => JB007 p r h) (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0) := by
  obtain ⟨-, -, -, hlim, -, -⟩ := hclass
  have key : ∀ i j : Fin 24,
      Tendsto (fun h : ℝ => uMer086 p r h i * B096 h i j * uMer086 p r h j
        + vMer086 p r h i * B096 h i j * vMer086 p r h j)
        (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0) := by
    intro i j
    have hg : Tendsto (fun h : ℝ => 6 * (|uMer086 p r h i| * |uMer086 p r h j|
        + |vMer086 p r h i| * |vMer086 p r h j|))
        (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0) := by
      have hu := ((hlim i).1.abs.mul (hlim j).1.abs)
      have hv := ((hlim i).2.abs.mul (hlim j).2.abs)
      have := (hu.add hv).const_mul (6 : ℝ)
      simpa using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [ioo_mem007] with h hh
    have hB := B096_entry_bound007 hh.1 hh.2 i j
    have hui := abs_nonneg (uMer086 p r h i)
    have huj := abs_nonneg (uMer086 p r h j)
    have hvi := abs_nonneg (vMer086 p r h i)
    have hvj := abs_nonneg (vMer086 p r h j)
    have hBn := abs_nonneg (B096 h i j)
    rw [Real.norm_eq_abs]
    refine le_trans (abs_add _ _) ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    nlinarith [mul_nonneg hui huj, mul_nonneg hvi hvj]
  have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin 24))
    (fun i _ => tendsto_finset_sum (Finset.univ : Finset (Fin 24))
      (fun j _ => key i j))
  simpa [JB007] using hsum

/-- **Equatorial endpoint.**  The actual field's own collar kills `JB` outright. -/
theorem JB_collar007 {n : ℤ} {p : Pair084} {r : ℝ} (hclass : ClassT093 n p r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0 : ℝ) δ, JB007 p r h = 0 := by
  obtain ⟨-, ⟨δ, hδ0, hδ1, hcol⟩, -, -, -, -⟩ := hclass
  refine ⟨δ, hδ0, hδ1, ?_⟩
  intro h hh
  refine Finset.sum_eq_zero ?_
  intro i _
  refine Finset.sum_eq_zero ?_
  intro j _
  rw [(hcol h hh i).1, (hcol h hh j).1, (hcol h hh i).2, (hcol h hh j).2]
  ring

/-- **P007, the frozen primary event, unconditional in the SIX ORIGINAL
hypotheses.**  No `ClassT093` premise, no coefficient equality and no generic
boundedness survives. -/
theorem actual_B_current_endpoints007
    (n : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n p r) :
    Tendsto (fun h : ℝ => JB007 p r h) (nhdsWithin 1 (Set.Iio (1 : ℝ))) (nhds 0)
      ∧ (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0 : ℝ) δ, JB007 p r h = 0)
      ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Set.Ioo ((1 : ℝ) / 2) 1, ∀ i j : Fin 24,
          |B096 h i j| ≤ M) := by
  obtain ⟨-, hclass⟩ :=
    KWHighJoin093.high_mode_actual_admission093 n p hp r hr hn hm
  exact ⟨JB_tendsto007 hclass, JB_collar007 hclass, B096_entry_bound_exists007⟩

end KWBCurrent007

#check @KWBCurrent007.actual_B_current_endpoints007
#print axioms KWBCurrent007.actual_B_current_endpoints007
