/-
  Packet 091 — the two P091 clauses, unconditional on the explicit profile class Y091.

  Lane A (SeedCalculus091) and lane B (GroundStateAlgebra091) discharge `Suppliers091`;
  lane C (SeedBoundary091) supplies the collar vanishing and the left-pole limit.
  Nothing below assumes remainder integrability: the raw-integral sign is obtained as a
  limit of compact integrals, never by assuming the fact it proves.
-/
import FamilyIIntegral091
import SeedCalculus091
import GroundStateAlgebra091
import SeedBoundary091
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWFamilyI091

open Set Filter Topology MeasureTheory

/-- The supplier record, discharged from lanes A and B. -/
theorem suppliers091 : Suppliers091 where
  sqPos := fun _ h0 h1 => sq_pos h0 h1
  sqSq := fun _ h0 h1 => sq_sq h0 h1
  derivF0 := hasDerivAt_f0
  derivF1 := hasDerivAt_f1
  derivF2 := fun _ h0 h1 => hasDerivAt_f2 h0 h1
  m01neg := fun _ h0 h1 => M01_neg h0 h1
  m02neg := fun _ h0 h1 => M02_neg h0 h1
  m12neg := fun _ h0 h1 => M12_neg h0 h1
  algebra := fun _ _ _ _ _ _ _ _ hh0 hh1 hs hs2 =>
    KWFamilyI091Algebra.groundstate_algebra091 hh0 hh1 hs hs2

variable {y : ℝ → (Fin 3 → ℝ)}

/-- **P091 clause (i), part 1** — the exact compact-interval ground-state identity for
the literal family-I matrix, with every supplier discharged. -/
theorem familyI_compact_identity (hy : Y091 y) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ t in a..b, E y t) = (∫ t in a..b, R y t) + (S y b - S y a) :=
  familyI_compact_identity091 suppliers091 hy ha hab hb

/-- **P091 clause (i), part 2** — the remainder is nonnegative throughout `Ioo 0 1`. -/
theorem familyI_remainder_nonneg (hy : Y091 y) {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    0 ≤ R y h :=
  familyI_remainder_nonneg091 suppliers091 hy hh

/-- The exhausting sequence of compact subintervals: left endpoints shrink to `0`
inside the profile's own collar, right endpoints increase to the pole. -/
noncomputable def aSeq (δ : ℝ) (n : ℕ) : ℝ := δ / 2 * (1 / ((n : ℝ) + 1))
/-- Right endpoints of the exhausting sequence. -/
noncomputable def bSeq (n : ℕ) : ℝ := 1 - 1 / 2 * (1 / ((n : ℝ) + 1))

theorem aSeq_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : 0 < aSeq δ n := by
  have : (0:ℝ) < (n : ℝ) + 1 := by positivity
  simp only [aSeq]
  positivity

theorem aSeq_le {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : aSeq δ n ≤ δ / 2 := by
  have hn : (1:ℝ) ≤ (n : ℝ) + 1 := by
    have : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have : δ / 2 * (1 / ((n : ℝ) + 1)) ≤ δ / 2 * 1 :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  simpa [aSeq] using this

theorem bSeq_lt_one (n : ℕ) : bSeq n < 1 := by
  have : (0:ℝ) < 1 / 2 * (1 / ((n : ℝ) + 1)) := by
    have : (0:ℝ) < (n : ℝ) + 1 := by positivity
    positivity
  simp only [bSeq]; linarith

theorem half_le_bSeq (n : ℕ) : (1:ℝ) / 2 ≤ bSeq n := by
  have hn : (1:ℝ) ≤ (n : ℝ) + 1 := by
    have : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have : (1:ℝ) / 2 * (1 / ((n : ℝ) + 1)) ≤ 1 / 2 * 1 :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  simp only [bSeq]; linarith

theorem aSeq_antitone {δ : ℝ} (hδ : 0 < δ) : Antitone (aSeq δ) := by
  intro m n hmn
  have hm : (0:ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
  have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have := Nat.cast_le (α := ℝ).2 hmn
    linarith
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    apply one_div_le_one_div_of_le hm hmn'
  simp only [aSeq]
  exact mul_le_mul_of_nonneg_left h1 (by linarith)

theorem bSeq_monotone : Monotone bSeq := by
  intro m n hmn
  have hm : (0:ℝ) < (m : ℝ) + 1 := by positivity
  have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have := Nat.cast_le (α := ℝ).2 hmn
    linarith
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm hmn'
  have : (1:ℝ) / 2 * (1 / ((n : ℝ) + 1)) ≤ 1 / 2 * (1 / ((m : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  simp only [bSeq]; linarith

theorem aSeq_tendsto (δ : ℝ) : Tendsto (aSeq δ) atTop (𝓝 0) := by
  have h2 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2)
  have he : aSeq δ = fun n : ℕ => δ / 2 * (1 / ((n : ℝ) + 1)) := rfl
  rw [he]
  simpa using h2

theorem bSeq_tendsto : Tendsto bSeq atTop (𝓝 1) := by
  have h2 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((1:ℝ) / 2)
  have h3 := Filter.Tendsto.const_sub (1 : ℝ) h2
  have he : bSeq = fun n : ℕ => 1 - 1 / 2 * (1 / ((n : ℝ) + 1)) := rfl
  rw [he]
  simpa using h3

/-- **P091 clause (ii)** — for every profile in the explicit class `Y091`, the raw
Lebesgue integral of the literal family-I energy on `Ioo 0 1` is nonnegative. -/
theorem familyI_profile_nonneg091 (hy : Y091 y) :
    0 ≤ ∫ t in Ioo (0 : ℝ) 1, E y t := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := hy.collar
  have hab : ∀ n : ℕ, aSeq δ n ≤ bSeq n := fun n =>
    le_trans (le_trans (aSeq_le hδ0 n) (by linarith)) (half_le_bSeq n)
  have hmono : Monotone (fun n : ℕ => Ioo (aSeq δ n) (bSeq n)) := by
    intro m n hmn
    exact Ioo_subset_Ioo (aSeq_antitone hδ0 hmn) (bSeq_monotone hmn)
  have hunion : (⋃ n : ℕ, Ioo (aSeq δ n) (bSeq n)) = Ioo (0 : ℝ) 1 := by
    apply Subset.antisymm
    · exact iUnion_subset fun n =>
        Ioo_subset_Ioo (le_of_lt (aSeq_pos hδ0 n)) (le_of_lt (bSeq_lt_one n))
    · intro t ht
      have e1 : ∀ᶠ n : ℕ in atTop, aSeq δ n < t := (aSeq_tendsto δ).eventually_lt_const ht.1
      have e2 : ∀ᶠ n : ℕ in atTop, t < bSeq n := (bSeq_tendsto).eventually_const_lt ht.2
      obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
      exact mem_iUnion.2 ⟨n, hn1, hn2⟩
  have hint : IntegrableOn (fun t => E y t) (⋃ n : ℕ, Ioo (aSeq δ n) (bSeq n)) volume := by
    rw [hunion]; exact hy.integ
  have htend : Tendsto (fun n : ℕ => ∫ x in Ioo (aSeq δ n) (bSeq n), E y x) atTop
      (𝓝 (∫ x in ⋃ n : ℕ, Ioo (aSeq δ n) (bSeq n), E y x)) :=
    tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioo) hmono hint
  rw [hunion] at htend
  -- lower bound by the boundary form at the right endpoint
  have hlow : ∀ n : ℕ, S y (bSeq n) ≤ ∫ x in Ioo (aSeq δ n) (bSeq n), E y x := by
    intro n
    have hid : (∫ x in Ioo (aSeq δ n) (bSeq n), E y x) = ∫ x in (aSeq δ n)..(bSeq n), E y x := by
      rw [intervalIntegral.integral_of_le (hab n), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hmemIoo : ∀ u ∈ Icc (aSeq δ n) (bSeq n), u ∈ Ioo (0:ℝ) 1 := by
      intro u hu
      exact ⟨lt_of_lt_of_le (aSeq_pos hδ0 n) hu.1, lt_of_le_of_lt hu.2 (bSeq_lt_one n)⟩
    have hR : 0 ≤ ∫ x in (aSeq δ n)..(bSeq n), R y x :=
      intervalIntegral.integral_nonneg (hab n)
        (fun u hu => familyI_remainder_nonneg hy (hmemIoo u hu))
    have hSa : S y (aSeq δ n) = 0 :=
      S_eq_zero_on_collar y hδ ⟨aSeq_pos hδ0 n, lt_of_le_of_lt (aSeq_le hδ0 n) (by linarith)⟩
    rw [hid, familyI_compact_identity hy (aSeq_pos hδ0 n) (hab n) (bSeq_lt_one n), hSa]
    linarith
  -- the boundary form tends to zero along the right endpoints
  have hb : Tendsto bSeq atTop (𝓝[<] (1:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ bSeq_tendsto
      (Eventually.of_forall fun n => bSeq_lt_one n)
  have hS0 : Tendsto (fun n : ℕ => S y (bSeq n)) atTop (𝓝 0) :=
    (S_tendsto_zero y hy.bdd0 hy.bdd1 hy.decay2).comp hb
  exact le_of_tendsto_of_tendsto' hS0 htend hlow

end KWFamilyI091
