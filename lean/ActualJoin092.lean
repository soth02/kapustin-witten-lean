/-
Packet 092 — the CONDITIONAL parent join.

Everything the three helper lanes owe is written here as an explicit `Prop`
specification with fully explicit binders, so this module compiles against the
frozen lane statements while the lanes build (the accepted hypothesis-first
assembly pattern).  `FamilyIActual092` discharges all three specifications from
the compiled lane theorems and states the unconditional targets.

Nothing here assumes a sign, an identity, an endpoint limit of `S`, remainder
integrability, seed membership, a derivative bound or any physical/profile
correspondence: every such fact is either proved in `ZeroPole092`, listed in one
of the three specifications below, or supplied by the accepted packet-091 theorem.
-/
import ZeroPole092
import FamilyIFinal091

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWActualJoin092

open KWAdmission092
open KWZeroPole092
open KWInteger084
open Set

/-! ### 1. The three frozen lane specifications. -/

/-- Lane B's contracted statement: a local `C^1` chart whose third coordinate
vanishes at the chart origin controls the profile's values, its `O(s)` decay, and
its `s`-weighted derivatives on a left neighbourhood of the pole. -/
def ChartBoundsSpec092 : Prop :=
  ∀ (F : ℝ × ℝ → (Fin 3 → ℝ)) (y : ℝ → (Fin 3 → ℝ)) (ρ₀ : ℝ),
    ContDiffAt ℝ 1 F (0, 0) → F (0, 0) 2 = 0 → 0 < ρ₀ → ρ₀ < 1 →
    (∀ h ∈ Ioo ρ₀ (1 : ℝ), y h = F (Real.sqrt (1 - h ^ 2), 0)) →
    ∃ C ρ : ℝ, 0 ≤ C ∧ ρ₀ ≤ ρ ∧ ρ < 1 ∧
      (∀ h ∈ Ioo ρ (1 : ℝ),
          |y h 0| ≤ C ∧ |y h 1| ≤ C ∧ |y h 2| ≤ C * Real.sqrt (1 - h ^ 2) ∧
          ∀ i : Fin 3, Real.sqrt (1 - h ^ 2) * |deriv (fun t => y t i) h| ≤ C) ∧
      Filter.Tendsto (fun h => y h 2) (nhdsWithin 1 (Iio (1 : ℝ))) (nhds 0)

/-- Lane C's contracted statement: the LITERAL signed family-I energy of packet
091 is integrable on the whole open interval, from interior `C^1`, the profile's
own collar and the displayed weighted bounds. -/
def BlockIntegrabilitySpec092 : Prop :=
  ∀ (y : ℝ → (Fin 3 → ℝ)) (δ C ρ : ℝ),
    (∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => y t i) (Ioo (0 : ℝ) 1)) →
    0 < δ → δ < 1 → (∀ t ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3, y t i = 0) →
    0 ≤ C → 0 < ρ → ρ < 1 →
    (∀ h ∈ Ioo ρ (1 : ℝ),
        |y h 0| ≤ C ∧ |y h 1| ≤ C ∧ |y h 2| ≤ C * Real.sqrt (1 - h ^ 2) ∧
        ∀ i : Fin 3, Real.sqrt (1 - h ^ 2) * |KWFamilyI091.dy y i h| ≤ C) →
    MeasureTheory.IntegrableOn (fun t => KWFamilyI091.E y t) (Ioo (0 : ℝ) 1)
      MeasureTheory.volume

/-! ### 2. The generic five-clause join. -/

/-- **The admission engine.**  Interior `C^1`, a collar, a genuine local `C^1`
chart agreeing with the profile along the ray, and the vanishing of the chart's
third coordinate at the origin give every clause of the unchanged `Y091`. -/
theorem Y091_of_chart092 (hB : ChartBoundsSpec092) (hC : BlockIntegrabilitySpec092)
    (y : ℝ → (Fin 3 → ℝ)) (F : ℝ × ℝ → (Fin 3 → ℝ))
    (hsm : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => y t i) (Ioo (0 : ℝ) 1))
    (hcol : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3, y t i = 0)
    (hFs : ContDiffAt ℝ 1 F (0, 0)) (hF2 : F (0, 0) 2 = 0)
    (hagree : ∀ h ∈ Ioo (0 : ℝ) 1, y h = F (Real.sqrt (1 - h ^ 2), 0)) :
    KWFamilyI091.Y091 y := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := hcol
  have hagree' : ∀ h ∈ Ioo ((1 : ℝ) / 2) (1 : ℝ), y h = F (Real.sqrt (1 - h ^ 2), 0) := by
    intro h hh
    exact hagree h ⟨by linarith [hh.1], hh.2⟩
  obtain ⟨C, ρ, hC0, hρ0', hρ1, hbnd, hdec⟩ :=
    hB F y (1 / 2) hFs hF2 (by norm_num) (by norm_num) hagree'
  have hρ0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) hρ0'
  refine
    { smooth := hsm
      collar := ⟨δ, hδ0, hδ1, hδ⟩
      bdd0 := ⟨C, ρ, hρ0, hρ1, fun t ht => (hbnd t ht).1⟩
      bdd1 := ⟨C, ρ, hρ0, hρ1, fun t ht => (hbnd t ht).2.1⟩
      decay2 := hdec
      integ := ?_ }
  exact hC y δ C ρ hsm hδ0 hδ1 hδ hC0 hρ0 hρ1 hbnd

/-! ### 3. The four actual profiles, conditional on the three lane specifications
and on lane A's interior regularity and collar. -/

/-- Family-A real profile of an actual zero-mode core pair lies in `Y091`. -/
theorem uA_Y091_092 (hB : ChartBoundsSpec092) (hC : BlockIntegrabilitySpec092)
    (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 p r)
    (hsm : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => KWAdmission092.uA092 p r t i) (Ioo (0 : ℝ) 1))
    (hcol : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3, KWAdmission092.uA092 p r t i = 0) :
    KWFamilyI091.Y091 (KWAdmission092.uA092 p r) :=
  Y091_of_chart092 hB hC _ (chartUA092 p r) hsm hcol
    (contDiffAt_chartUA092 p hp r) (chartUA_origin_two092 p r hm)
    (fun h hh => agree_uA092 p r h hh.1 hh.2)

/-- Family-B real profile of an actual zero-mode core pair lies in `Y091`. -/
theorem uB_Y091_092 (hB : ChartBoundsSpec092) (hC : BlockIntegrabilitySpec092)
    (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 p r)
    (hsm : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => KWAdmission092.uB092 p r t i) (Ioo (0 : ℝ) 1))
    (hcol : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3, KWAdmission092.uB092 p r t i = 0) :
    KWFamilyI091.Y091 (KWAdmission092.uB092 p r) :=
  Y091_of_chart092 hB hC _ (chartUB092 p r) hsm hcol
    (contDiffAt_chartUB092 p hp r) (chartUB_origin_two092 p r hm)
    (fun h hh => agree_uB092 p r h hh.1 hh.2)

/-- Family-A imaginary profile of an actual zero-mode core pair lies in `Y091`. -/
theorem vA_Y091_092 (hB : ChartBoundsSpec092) (hC : BlockIntegrabilitySpec092)
    (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 p r)
    (hsm : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => KWAdmission092.vA092 p r t i) (Ioo (0 : ℝ) 1))
    (hcol : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3, KWAdmission092.vA092 p r t i = 0) :
    KWFamilyI091.Y091 (KWAdmission092.vA092 p r) :=
  Y091_of_chart092 hB hC _ (chartVA092 p r) hsm hcol
    (contDiffAt_chartVA092 p hp r) (chartVA_origin_two092 p r hm)
    (fun h hh => agree_vA092 p r h hh.1 hh.2)

/-- Family-B imaginary profile of an actual zero-mode core pair lies in `Y091`. -/
theorem vB_Y091_092 (hB : ChartBoundsSpec092) (hC : BlockIntegrabilitySpec092)
    (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 p r)
    (hsm : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => KWAdmission092.vB092 p r t i) (Ioo (0 : ℝ) 1))
    (hcol : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ t ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3, KWAdmission092.vB092 p r t i = 0) :
    KWFamilyI091.Y091 (KWAdmission092.vB092 p r) :=
  Y091_of_chart092 hB hC _ (chartVB092 p r) hsm hcol
    (contDiffAt_chartVB092 p hp r) (chartVB_origin_two092 p r hm)
    (fun h hh => agree_vB092 p r h hh.1 hh.2)

end KWActualJoin092
