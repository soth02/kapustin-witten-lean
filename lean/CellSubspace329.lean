import Statement170
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace HRKFiniteRank314
open MeasureTheory Set

abbrev SP := KWA3StaticSlices.SpatialPoint
abbrev S := KWRegularityImports.Slot
abbrev F := EuclideanSpace ℝ S
abbrev Grid (N : ℕ) := Fin 3 → Fin N

noncomputable def L (R : ℝ) : ℝ := 2 * R + 2
noncomputable def ell (R : ℝ) (N : ℕ) : ℝ := 2 * L R / (N : ℝ)
noncomputable def corner (R : ℝ) (N : ℕ) (k : Grid N) : SP :=
  fun a => -L R + (k a : ℝ) * ell R N
noncomputable def closedCell (R : ℝ) (N : ℕ) (k : Grid N) : Set SP :=
  Set.pi Set.univ (fun a => Set.Icc (corner R N k a)
    (corner R N k a + ell R N))
noncomputable def halfOpenCell (R : ℝ) (N : ℕ) (k : Grid N) : Set SP :=
  Set.pi Set.univ (fun a => Set.Ico (corner R N k a)
    (corner R N k a + ell R N))
noncomputable def mu (R : ℝ) : Measure SP :=
  volume.restrict (KWEnergyRestrict170.Uset R)
noncomputable def mean (R : ℝ) (N : ℕ) (w : SP → F) (k : Grid N) : F :=
  ell R N ^ (-3 : ℤ) • (∫ z in closedCell R N k, w z)
noncomputable def pnField (R : ℝ) (N : ℕ) (w : SP → F) : SP → F :=
  fun z => ∑ k : Grid N,
    (halfOpenCell R N k).indicator (fun _ => mean R N w k) z
noncomputable def basisField (R : ℝ) (N : ℕ) (k : Grid N) (i : S) : SP → F :=
  (halfOpenCell R N k).indicator (fun _ => EuclideanSpace.single i (1 : ℝ))

/-- An in-domain point forces positive radius; otherwise the domain is empty. -/
theorem uset_subset_box (R : ℝ) :
    KWEnergyRestrict170.Uset R ⊆
      Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-|L R|) |L R|) := by
  intro z hz
  have hs : Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) < L R := hz.1
  have hL : 0 < L R := lt_of_le_of_lt (Real.sqrt_nonneg _) hs
  rw [abs_of_pos hL]
  intro a _
  have hcoord : z a ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    fin_cases a
    · change z 0 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
      nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)]
    · change z 1 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)]
    · change z 2 ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have habs : |z a| ≤ L R := (Real.abs_le_sqrt hcoord).trans hs.le
  exact abs_le.mp habs

instance mu_finite (R : ℝ) : IsFiniteMeasure (mu R) := by
  apply isFiniteMeasure_restrict.mpr
  exact ((measure_mono (uset_subset_box R)).trans_lt
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc)).measure_lt_top).ne

theorem halfOpenCell_measurable (R : ℝ) (N : ℕ) (k : Grid N) :
    MeasurableSet (halfOpenCell R N k) := by
  exact (measurableSet_pi Set.countable_univ).mpr
    (Or.inl (fun _ _ => measurableSet_Ico))

theorem basisField_memLp (R : ℝ) (N : ℕ) (k : Grid N) (i : S) :
    MemLp (basisField R N k i) 2 (mu R) := by
  exact (memLp_const (EuclideanSpace.single i (1 : ℝ))).indicator
    (halfOpenCell_measurable R N k)

theorem pnField_memLp (R : ℝ) (N : ℕ) (w : SP → F) :
    MemLp (pnField R N w) 2 (mu R) := by
  simpa only [pnField] using
    (memLp_finset_sum (Finset.univ : Finset (Grid N))
      (f := fun k => (halfOpenCell R N k).indicator (fun _ => mean R N w k))
      (fun k _ => (memLp_const (mean R N w k)).indicator
        (halfOpenCell_measurable R N k)))

noncomputable def basisClass (R : ℝ) (N : ℕ) (k : Grid N) (i : S) : Lp F 2 (mu R) :=
  (basisField_memLp R N k i).toLp (basisField R N k i)
noncomputable def pnClass (R : ℝ) (N : ℕ) (w : SP → F) : Lp F 2 (mu R) :=
  (pnField_memLp R N w).toLp (pnField R N w)
noncomputable def cellSpan (R : ℝ) (N : ℕ) : Submodule ℝ (Lp F 2 (mu R)) :=
  Submodule.span ℝ (Set.range (fun j : Grid N × S => basisClass R N j.1 j.2))

theorem cellSpan_finiteDimensional (R : ℝ) (N : ℕ) :
    FiniteDimensional ℝ (cellSpan R N) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem cellSpan_finrank_le (R : ℝ) (N : ℕ) :
    Module.finrank ℝ (cellSpan R N) ≤ 24 * N ^ 3 := by
  letI := cellSpan_finiteDimensional R N
  have h := finrank_range_le_card (R := ℝ)
    (fun j : Grid N × S => basisClass R N j.1 j.2)
  simpa [cellSpan, Set.finrank, Grid, S, KWRegularityImports.Slot,
    Fintype.card_fun, Fintype.card_prod, Nat.mul_comm] using h

/-- Quotienting commutes with a finite sum; the integrability proofs are explicit. -/
theorem toLp_finset_sum {I : Type*} (R : ℝ) (s : Finset I)
    (g : I → SP → F) (hg : ∀ i, MemLp (g i) 2 (mu R)) :
    (memLp_finset_sum' s (fun i _ => hg i)).toLp (∑ i ∈ s, g i) =
      ∑ i ∈ s, (hg i).toLp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      change ((hg i).add (memLp_finset_sum' s (fun j _ => hg j))).toLp
        (g i + ∑ j ∈ s, g j) = (hg i).toLp (g i) + ∑ j ∈ s, (hg j).toLp (g j)
      rw [MemLp.toLp_add, ih]

theorem vector_decomposition (v : F) :
    (∑ i : S, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  classical
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun S ℝ).sum_repr v

theorem pnField_decomposition (R : ℝ) (N : ℕ) (w : SP → F) :
    pnField R N w = ∑ k : Grid N, ∑ i : S, mean R N w k i • basisField R N k i := by
  classical
  funext z
  simp only [pnField, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hz : z ∈ halfOpenCell R N k
  · simp only [basisField, Set.indicator_of_mem hz]
    exact (vector_decomposition (mean R N w k)).symm
  · simp [basisField, hz]

theorem pnClass_decomposition (R : ℝ) (N : ℕ) (w : SP → F) :
    pnClass R N w =
      ∑ k : Grid N, ∑ i : S, mean R N w k i • basisClass R N k i := by
  classical
  let g : Grid N → S → SP → F :=
    fun k i => mean R N w k i • basisField R N k i
  have hg : ∀ k i, MemLp (g k i) 2 (mu R) :=
    fun k i => (basisField_memLp R N k i).const_smul _
  have hk : ∀ k, MemLp (∑ i : S, g k i) 2 (mu R) :=
    fun k => memLp_finset_sum' Finset.univ (fun i _ => hg k i)
  have hall : MemLp (∑ k : Grid N, ∑ i : S, g k i) 2 (mu R) :=
    memLp_finset_sum' Finset.univ (fun k _ => hk k)
  calc
    pnClass R N w = hall.toLp (∑ k : Grid N, ∑ i : S, g k i) :=
      MemLp.toLp_congr (pnField_memLp R N w) hall
        (Filter.Eventually.of_forall (congrFun (pnField_decomposition R N w)))
    _ = ∑ k : Grid N, (hk k).toLp (∑ i : S, g k i) :=
      toLp_finset_sum R Finset.univ _ hk
    _ = ∑ k : Grid N, ∑ i : S, (hg k i).toLp (g k i) := by
      apply Finset.sum_congr rfl
      intro k _
      exact toLp_finset_sum R Finset.univ (g k) (hg k)
    _ = ∑ k : Grid N, ∑ i : S, mean R N w k i • basisClass R N k i := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      exact MemLp.toLp_const_smul _ (basisField_memLp R N k i)

theorem pnClass_mem_cellSpan (R : ℝ) (N : ℕ) (w : SP → F) :
    pnClass R N w ∈ cellSpan R N := by
  classical
  rw [pnClass_decomposition]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, i), rfl⟩)

end HRKFiniteRank314
