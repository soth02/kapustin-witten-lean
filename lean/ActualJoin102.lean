/-
Packet 102 -- **hypothesis-first parent join** (compiled while the lanes run).

Every lane deliverable enters here as an explicitly bound HYPOTHESIS, so the
integration algebra is certified before any lane lands.  Nothing mathematical is
assumed about the actual fields: the only inputs are

  hA : lane A, raw-table continuity on the interior,
  hB : lane B, the weighted scalar estimate for the frozen family,
  hC : lane C, the universal table-to-family correspondence,

plus the ALREADY ACCEPTED universal bridge
`KWPhysicalBridge098.R096_eq_Rtab098_all` and the accepted 101 consumers.
The unconditional statements live in `RActual102.lean` / `PotentialClosed102.lean`,
which discharge hA/hB/hC from the compiled lane modules.
-/
import RFamilyData102
import PhysicalMatrixEq098
import PotentialIntegral101

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWActualJoin102

open KWRFamily102 KWPhysK2096 KWSparse097 KWInteger084

/-- `0 < sq096 h` on the open interval. -/
theorem sq096_pos102 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < sq096 h := by
  have : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  exact Real.sqrt_pos.mpr this

/-- `h^2 + (sq096 h)^2 = 1` on the open interval. -/
theorem sq096_sq102 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : h ^ 2 + sq096 h ^ 2 = 1 := by
  have hnn : (0:ℝ) ≤ 1 - h ^ 2 := by nlinarith
  have : sq096 h ^ 2 = 1 - h ^ 2 := Real.sq_sqrt hnn
  rw [this]; ring

/-- **Clause R1 from lane A.**  Actual interior continuity of every `R096` entry. -/
theorem r_continuous102_of
    (hA : ∀ i j : Fin 24, ContinuousOn (fun h : ℝ => Rtab097 h i j) (Set.Ioo (0:ℝ) 1)) :
    ∀ i j : Fin 24, ContinuousOn (fun h : ℝ => R096 h i j) (Set.Ioo (0:ℝ) 1) := by
  intro i j
  refine (hA i j).congr ?_
  intro x hx
  exact KWPhysicalBridge098.R096_eq_Rtab098_all x hx.1 hx.2 i j

/-- **Clause R2 from lanes B and C.**  A uniform `p096`-weighted entry bound on
every pole interval `Ioo ρ 1`, with the explicit constant `4 + 2/ρ^2`. -/
theorem r_weighted_bound102_of
    (hB : ∀ ρ h s x : ℝ, 0 < ρ → ρ < h → h < 1 → 0 < s → h ^ 2 + s ^ 2 = 1 →
      RFamily102 h s x → (1 - h ^ 2) * |x| ≤ 4 + 2 / ρ ^ 2)
    (hC : ∀ h : ℝ, 0 < h → h < 1 → ∀ i j : Fin 24,
      RFamily102 h (sq096 h) (Rtab097 h i j)) :
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ MR : ℝ, ∀ (i j : Fin 24), ∀ h ∈ Set.Ioo ρ 1,
      p096 h * |R096 h i j| ≤ MR := by
  intro ρ hρ0 hρ1
  refine ⟨4 + 2 / ρ ^ 2, ?_⟩
  intro i j h hh
  obtain ⟨hρh, hh1⟩ := hh
  have h0 : (0:ℝ) < h := lt_trans hρ0 hρh
  have hbr : R096 h i j = Rtab097 h i j := KWPhysicalBridge098.R096_eq_Rtab098_all h h0 hh1 i j
  have hp : p096 h = 1 - h ^ 2 := rfl
  rw [hbr, hp]
  exact hB ρ h (sq096 h) (Rtab097 h i j) hρ0 hρh hh1 (sq096_pos102 h0 hh1)
    (sq096_sq102 h0 hh1) (hC h h0 hh1 i j)

/-- **Both accepted-101 clauses at once.** -/
theorem r_clauses102_of
    (hA : ∀ i j : Fin 24, ContinuousOn (fun h : ℝ => Rtab097 h i j) (Set.Ioo (0:ℝ) 1))
    (hB : ∀ ρ h s x : ℝ, 0 < ρ → ρ < h → h < 1 → 0 < s → h ^ 2 + s ^ 2 = 1 →
      RFamily102 h s x → (1 - h ^ 2) * |x| ≤ 4 + 2 / ρ ^ 2)
    (hC : ∀ h : ℝ, 0 < h → h < 1 → ∀ i j : Fin 24,
      RFamily102 h (sq096 h) (Rtab097 h i j)) :
    KWPotentialIntegral101.RClauses101 :=
  ⟨r_continuous102_of hA, r_weighted_bound102_of hB hC⟩

/-- **Actual `R` quadratic-sum integrability**, original hypotheses only once the
three lane clauses are discharged. -/
theorem rSum_integrable102_of
    (hA : ∀ i j : Fin 24, ContinuousOn (fun h : ℝ => Rtab097 h i j) (Set.Ioo (0:ℝ) 1))
    (hB : ∀ ρ h s x : ℝ, 0 < ρ → ρ < h → h < 1 → 0 < s → h ^ 2 + s ^ 2 = 1 →
      RFamily102 h s x → (1 - h ^ 2) * |x| ≤ 4 + 2 / ρ ^ 2)
    (hC : ∀ h : ℝ, 0 < h → h < 1 → ∀ i j : Fin 24,
      RFamily102 h (sq096 h) (Rtab097 h i j))
    (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (KWPotentialIntegral101.rSum101 q r)
      KWPotentialIntegral101.I101 :=
  KWPotentialIntegral101.rSum_integrable101_of n q hq r hr hn hm
    (r_continuous102_of hA) (r_weighted_bound102_of hB hC)

/-- **P102 modulo the three lane clauses.** -/
theorem actual_potential_integral102_of
    (hA : ∀ i j : Fin 24, ContinuousOn (fun h : ℝ => Rtab097 h i j) (Set.Ioo (0:ℝ) 1))
    (hB : ∀ ρ h s x : ℝ, 0 < ρ → ρ < h → h < 1 → 0 < s → h ^ 2 + s ^ 2 = 1 →
      RFamily102 h s x → (1 - h ^ 2) * |x| ≤ 4 + 2 / ρ ^ 2)
    (hC : ∀ h : ℝ, 0 < h → h < 1 → ∀ i j : Fin 24,
      RFamily102 h (sq096 h) (Rtab097 h i j))
    (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    MeasureTheory.IntegrableOn (KWPotentialIntegral101.potential101 n q r)
        KWPotentialIntegral101.I101 ∧
      MeasureTheory.IntegrableOn (KWPotentialIntegral101.margin101 n q r)
        KWPotentialIntegral101.I101 ∧
      (∫ h in KWPotentialIntegral101.I101, KWPotentialIntegral101.margin101 n q r h)
        ≤ ∫ h in KWPotentialIntegral101.I101, KWPotentialIntegral101.potential101 n q r h :=
  KWPotentialIntegral101.actual_potential_integral101 (r_clauses102_of hA hB hC) n q hq r hr hn hm

/-- **Nonnegativity modulo the three lane clauses.** -/
theorem actual_potential_integral_nonneg102_of
    (hA : ∀ i j : Fin 24, ContinuousOn (fun h : ℝ => Rtab097 h i j) (Set.Ioo (0:ℝ) 1))
    (hB : ∀ ρ h s x : ℝ, 0 < ρ → ρ < h → h < 1 → 0 < s → h ^ 2 + s ^ 2 = 1 →
      RFamily102 h s x → (1 - h ^ 2) * |x| ≤ 4 + 2 / ρ ^ 2)
    (hC : ∀ h : ℝ, 0 < h → h < 1 → ∀ i j : Fin 24,
      RFamily102 h (sq096 h) (Rtab097 h i j))
    (n : ℤ) (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n q r) :
    0 ≤ ∫ h in KWPotentialIntegral101.I101, KWPotentialIntegral101.potential101 n q r h :=
  KWPotentialIntegral101.actual_potential_integral_nonneg101
    (r_clauses102_of hA hB hC) n q hq r hr hn hm

end KWActualJoin102
