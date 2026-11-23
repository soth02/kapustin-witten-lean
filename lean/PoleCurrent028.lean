/-
zero-passage-full-028 / PoleCurrent028: J1, the pole-end limit of the actual
zero-mode boundary current, from the accepted 019 pole profiles and the accepted
020 pole-matrix limit and pole zeros.  No sign, no integrability, no existence.
Suppliers (exact accepted modules only): TraceRate019 (profile limits at the pole),
PoleZeros020 (pole zeros on Z), PoleMatrix020 (B096 entrywise limit -projection_Z).
-/
import TraceRate019
import PoleZeros020
import PoleMatrix020

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
namespace KWPassageF028
open Set Filter Topology
open KWInteger084 KWData086 KWCurrent009 KWBounds015 KWActual070 KWPhysK2096
open KWPassage019 KWPoleRates020 KWPoleMatrix020

/-- Real and imaginary pole vectors (the literal 019/020 objects). -/
def poleRe028 (q : Pair084) (r : ℝ) : Fin 24 → ℝ := fun j => (X070 q.1 q.2 r northPole019 j).re
def poleIm028 (q : Pair084) (r : ℝ) : Fin 24 → ℝ := fun j => (X070 q.1 q.2 r northPole019 j).im
/-- The pole matrix `-projection_Z` (entrywise limit of `B096`). -/
def poleMat028 : Fin 24 → Fin 24 → ℝ := fun i j => -(projection_Z i j)

theorem uMer_tendsto028 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (j : Fin 24) :
    Tendsto (fun h : ℝ => uMer086 q r h j) (nhdsWithin 1 (Iio 1)) (nhds (poleRe028 q r j)) :=
  actual_profile_tendsto_pole_re019 q hq r j

theorem vMer_tendsto028 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (j : Fin 24) :
    Tendsto (fun h : ℝ => vMer086 q r h j) (nhdsWithin 1 (Iio 1)) (nhds (poleIm028 q r j)) :=
  actual_profile_tendsto_pole_im019 q hq r j

/-- Composite limit of a coordinate-wise convergent quadratic form (finite sums/products). -/
theorem Qf_tendsto028 {x y : ℝ → Fin 24 → ℝ} {x0 y0 : Fin 24 → ℝ} {M0 : Fin 24 → Fin 24 → ℝ}
    (hx : ∀ i, Tendsto (fun h => x h i) (nhdsWithin (1:ℝ) (Iio 1)) (nhds (x0 i)))
    (hy : ∀ j, Tendsto (fun h => y h j) (nhdsWithin (1:ℝ) (Iio 1)) (nhds (y0 j)))
    (hM : ∀ i j, Tendsto (fun h => B096 h i j) (nhdsWithin (1:ℝ) (Iio 1)) (nhds (M0 i j))) :
    Tendsto (fun h => Qf009 (x h) (B096 h) (y h)) (nhdsWithin (1:ℝ) (Iio 1)) (nhds (Qf009 x0 M0 y0)) := by
  unfold Qf009
  refine tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ => ?_))
  exact ((hx i).mul (hM i j)).mul (hy j)

/-- **J1 (literal value).**  The actual zero-mode current tends, as `h → 1⁻`, to the
pole quadratic form `Qf U (-projection_Z) U + Qf V (-projection_Z) V`. -/
theorem pole_current_limit_value028 (q : Pair084) (hq : PairCore084 q) (r : ℝ) :
    Tendsto (fun h : ℝ => current009 0 q r h) (nhdsWithin 1 (Iio 1))
      (nhds (Qf009 (poleRe028 q r) poleMat028 (poleRe028 q r)
            + Qf009 (poleIm028 q r) poleMat028 (poleIm028 q r))) := by
  have hB : ∀ i j, Tendsto (fun h => B096 h i j) (nhdsWithin (1:ℝ) (Iio 1)) (nhds (poleMat028 i j)) :=
    fun i j => B096_tendsto_pole020 i j
  have hu := Qf_tendsto028 (uMer_tendsto028 q hq r) (uMer_tendsto028 q hq r) hB
  have hv := Qf_tendsto028 (vMer_tendsto028 q hq r) (vMer_tendsto028 q hq r) hB
  have hsum := hu.add hv
  refine hsum.congr' ?_
  filter_upwards with h
  simp [current009]

/-- Off-diagonal entries of `projZN` vanish (576 closed literal leaves, `rfl`; the matcher `split`
route hit the known heartbeat reset, preserved in build/logs/attempts). -/
theorem projZN_of_ne028 (i j : Fin 24) (hij : i ≠ j) : projZN i.val j.val = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- Diagonal entries of `projZN` vanish off `Z` (24 cases). -/
theorem projZN_diag028 (i : Fin 24) (hi : i ∉ Zset020) : projZN i.val i.val = 0 := by
  fin_cases i <;> first | exact absurd (by decide) hi | rfl

/-- The pole quadratic form vanishes: `projection_Z` is supported on the diagonal of `Z`,
where the pole coordinates vanish (accepted Z020). -/
theorem pole_form_zero028 (x : Fin 24 → ℝ)
    (hx : ∀ j ∈ Zset020, x j = 0) : Qf009 x poleMat028 x = 0 := by
  unfold Qf009 poleMat028
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ Zset020
    · rw [hx i hi]; ring
    · rw [projection_Z_def, projZN_diag028 i hi]; ring
  · intro j _ hji
    rw [projection_Z_def, projZN_of_ne028 _ _ (Ne.symm hji)]; ring
  · intro h; exact absurd (Finset.mem_univ i) h

theorem poleRe_zero028 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r) : ∀ j ∈ Zset020, poleRe028 q r j = 0 :=
  fun j hj => (pole_zeros_all_r020 q r hm j hj).1
theorem poleIm_zero028 (q : Pair084) (r : ℝ) (hm : Mode084 0 q r) : ∀ j ∈ Zset020, poleIm028 q r j = 0 :=
  fun j hj => (pole_zeros_all_r020 q r hm j hj).2

/-- **J1.**  On `PairCore084 q`, `r > 0`, `Mode084 0 q r`: the actual zero-mode current
tends to `0` as `h → 1⁻` (original meridian coordinates). -/
theorem pole_current_limit028 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r) :
    Tendsto (fun h : ℝ => current009 0 q r h) (nhdsWithin 1 (Iio 1)) (nhds 0) := by
  have h := pole_current_limit_value028 q hq r
  rwa [pole_form_zero028 _ (poleRe_zero028 q r hm),
       pole_form_zero028 _ (poleIm_zero028 q r hm), add_zero] at h

-- The value theorem records the literal pole form; the consumer uses `pole_current_limit028`.
#print axioms pole_current_limit_value028
#print axioms pole_current_limit028

end KWPassageF028
