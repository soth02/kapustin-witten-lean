/-
Branch actual-picone-integral-007, owned module (B1), Stage C.

The literal frozen target: the ACTUAL meridian profiles at every `b : Bool` and
`i : Fin 24`, on the original `Ioo 0 1` with Lebesgue volume, and the literal
finite unweighted Euclidean sum of the 48 scalar identities.
-/
import PiconeFull007

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

noncomputable section

namespace KWPicone007

open KWInteger084
open KWData086
open KWHigh093
open KWIntegrability004

section Target

variable (n : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
  (hn : 2 ≤ n) (hm : Mode084 n p r)

include hp hr hn hm in
/-- **Primary target, scalar form.**  For every field `b` and coordinate `i`:
the shifted square is integrable on `Ioo 0 1`, and the Euclidean derivative
energy equals that positive square plus twice the value mass.  No `ClassT`,
derivative, integrability or endpoint premise survives. -/
theorem actual_picone_scalar007 (b : Bool) (i : Fin 24) :
    IntegrableOn
      (fun h : ℝ => (1 - h ^ 2) *
        (profileDeriv004 b p r h i - profile004 b p r h i / h) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume
    ∧ (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (profileDeriv004 b p r h i) ^ 2)
        = (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) *
              (profileDeriv004 b p r h i - profile004 b p r h i / h) ^ 2)
          + 2 * ∫ h in Set.Ioo (0:ℝ) 1, (profile004 b p r h i) ^ 2 := by
  obtain ⟨δ, C, ρ, hδ0, hδ1, hC, hρ0, hρ1, hcd, hcol, hbnd⟩ :=
    actual_clauses007 n p hp r hr hn hm
  have hd : ∀ h : ℝ, deriv (fun t : ℝ => profile004 b p r t i) h
      = profileDeriv004 b p r h i :=
    fun h => (profileDeriv004_eq_deriv b p r h i).symm
  have hI1 := sq_deriv_integrable007 n p hp r hr hn hm b i
  have hI2 := sq_shift_integrable007 n p hp r hr hn hm b i
  have hI3 := sq_value_integrable007 n p hp r hr hn hm b i
  refine ⟨hI2, ?_⟩
  have key := full_interval_identity007 (fun h : ℝ => profile004 b p r h i) δ C ρ
    (hcd b i) hδ0 hδ1 (hcol b i) hC hρ0 hρ1 (hbnd b i)
    (by simpa only [hd] using hI1) (by simpa only [hd] using hI2) hI3
  simpa only [hd] using key

/-- Sum–integral exchange over the literal `Bool × Fin 24` index set. -/
theorem integral_sum_exchange007 (g : Bool → Fin 24 → ℝ → ℝ)
    (hg : ∀ b i, IntegrableOn (g b i) (Set.Ioo (0:ℝ) 1) volume) :
    (∫ h in Set.Ioo (0:ℝ) 1, ∑ b : Bool, ∑ i : Fin 24, g b i h)
      = ∑ b : Bool, ∑ i : Fin 24, ∫ h in Set.Ioo (0:ℝ) 1, g b i h := by
  rw [MeasureTheory.integral_finset_sum Finset.univ
    (fun b _ => MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => hg b i))]
  exact Finset.sum_congr rfl
    (fun b _ => MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hg b i))

include hp hr hn hm in
/-- **Primary target, literal 48-coordinate Euclidean aggregate.**  The
unweighted `Bool × Fin 24` sums of the same three densities satisfy the same
identity, and the summed shifted square is integrable on `Ioo 0 1`. -/
theorem actual_picone_total007 :
    IntegrableOn
      (fun h : ℝ => ∑ b : Bool, ∑ i : Fin 24, (1 - h ^ 2) *
        (profileDeriv004 b p r h i - profile004 b p r h i / h) ^ 2)
      (Set.Ioo (0:ℝ) 1) volume
    ∧ (∫ h in Set.Ioo (0:ℝ) 1,
          ∑ b : Bool, ∑ i : Fin 24, (1 - h ^ 2) * (profileDeriv004 b p r h i) ^ 2)
        = (∫ h in Set.Ioo (0:ℝ) 1, ∑ b : Bool, ∑ i : Fin 24, (1 - h ^ 2) *
              (profileDeriv004 b p r h i - profile004 b p r h i / h) ^ 2)
          + 2 * ∫ h in Set.Ioo (0:ℝ) 1,
              ∑ b : Bool, ∑ i : Fin 24, (profile004 b p r h i) ^ 2 := by
  have hI1 := fun (b : Bool) (i : Fin 24) => sq_deriv_integrable007 n p hp r hr hn hm b i
  have hI2 := fun (b : Bool) (i : Fin 24) => sq_shift_integrable007 n p hp r hr hn hm b i
  have hI3 := fun (b : Bool) (i : Fin 24) => sq_value_integrable007 n p hp r hr hn hm b i
  refine ⟨MeasureTheory.integrable_finset_sum Finset.univ
      (fun b _ => MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => hI2 b i)), ?_⟩
  rw [integral_sum_exchange007 _ hI1, integral_sum_exchange007 _ hI2,
    integral_sum_exchange007 _ hI3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (actual_picone_scalar007 n p hp r hr hn hm b i).2

end Target

end KWPicone007

#check @KWPicone007.actual_picone_scalar007
#check @KWPicone007.actual_picone_total007
#print axioms KWPicone007.actual_picone_scalar007
#print axioms KWPicone007.actual_picone_total007
