/-
Packet 092 — the UNCONDITIONAL actual admission and the four raw profile signs.

The three lane specifications of `ActualJoin092` are discharged here from the
compiled lane theorems, lane A supplies interior `C^1` and the common collar, and
the parent's `ZeroPole092` supplies the actual zero-mode pole law and the chart/ray
identity.  The final statements assume ONLY `PairCore084 p`, `0 < r` and
`Mode084 0 p r`; no sign, bound, limit, integrability, seed membership or
physical/profile correspondence is assumed anywhere.
-/
import ActualJoin092
import InteriorCollar092
import ChartBounds092
import BlockIntegrability092

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWFamilyIActual092

open KWAdmission092
open KWActualJoin092
open KWInteger084
open Set

/-! ### 1. Discharging the two generic lane specifications. -/

theorem chartBoundsSpec092 : ChartBoundsSpec092 :=
  fun _F _y _ρ₀ hFs hF2 h1 h2 hag => KWLaneB092.chartBounds092 hFs hF2 h1 h2 hag

theorem blockIntegrabilitySpec092 : BlockIntegrabilitySpec092 :=
  fun _y _δ _C _ρ hsm hδ0 hδ1 hcol hC hρ0 hρ1 hb =>
    KWLaneC092.blockIntegrable092 hsm hδ0 hδ1 hcol hC hρ0 hρ1 hb

/-! ### 2. The four actual profiles satisfy the unchanged `Y091`. -/

theorem uA_admissible092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 p r) : KWFamilyI091.Y091 (KWAdmission092.uA092 p r) := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := KWLaneA092.all_collars092 p hp r hr
  exact uA_Y091_092 chartBoundsSpec092 blockIntegrabilitySpec092 p hp r hr hm
    (fun i => KWLaneA092.uA_contDiffOn092 p hp r i)
    ⟨δ, hδ0, hδ1, fun t ht i => (hδ t ht i).1⟩

theorem uB_admissible092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 p r) : KWFamilyI091.Y091 (KWAdmission092.uB092 p r) := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := KWLaneA092.all_collars092 p hp r hr
  exact uB_Y091_092 chartBoundsSpec092 blockIntegrabilitySpec092 p hp r hr hm
    (fun i => KWLaneA092.uB_contDiffOn092 p hp r i)
    ⟨δ, hδ0, hδ1, fun t ht i => (hδ t ht i).2.1⟩

theorem vA_admissible092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 p r) : KWFamilyI091.Y091 (KWAdmission092.vA092 p r) := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := KWLaneA092.all_collars092 p hp r hr
  exact vA_Y091_092 chartBoundsSpec092 blockIntegrabilitySpec092 p hp r hr hm
    (fun i => KWLaneA092.vA_contDiffOn092 p hp r i)
    ⟨δ, hδ0, hδ1, fun t ht i => (hδ t ht i).2.2.1⟩

theorem vB_admissible092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 p r) : KWFamilyI091.Y091 (KWAdmission092.vB092 p r) := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := KWLaneA092.all_collars092 p hp r hr
  exact vB_Y091_092 chartBoundsSpec092 blockIntegrabilitySpec092 p hp r hr hm
    (fun i => KWLaneA092.vB_contDiffOn092 p hp r i)
    ⟨δ, hδ0, hδ1, fun t ht i => (hδ t ht i).2.2.2⟩

/-! ### 3. **P092.**  All four admissions AND the four raw integral signs. -/

/-- **Packet 092 primary target.**  For every actual core pair, every positive
sampling radius and the actual integer-zero mode law, both signed family-I
selectors of both the real and the imaginary actual meridian coefficient families
satisfy the UNCHANGED profile class `KWFamilyI091.Y091`, and consequently the raw
Lebesgue integral of the literal signed family-I energy of each of the four
profiles on `Ioo 0 1` is nonnegative. -/
theorem familyI_actual_admission092 (p : Pair084) (hp : PairCore084 p) (r : ℝ)
    (hr : 0 < r) (hm : Mode084 0 p r) :
    (KWFamilyI091.Y091 (KWAdmission092.uA092 p r) ∧
     KWFamilyI091.Y091 (KWAdmission092.uB092 p r) ∧
     KWFamilyI091.Y091 (KWAdmission092.vA092 p r) ∧
     KWFamilyI091.Y091 (KWAdmission092.vB092 p r)) ∧
    ((0 : ℝ) ≤ ∫ t in Ioo (0 : ℝ) 1, KWFamilyI091.E (KWAdmission092.uA092 p r) t) ∧
    ((0 : ℝ) ≤ ∫ t in Ioo (0 : ℝ) 1, KWFamilyI091.E (KWAdmission092.uB092 p r) t) ∧
    ((0 : ℝ) ≤ ∫ t in Ioo (0 : ℝ) 1, KWFamilyI091.E (KWAdmission092.vA092 p r) t) ∧
    ((0 : ℝ) ≤ ∫ t in Ioo (0 : ℝ) 1, KWFamilyI091.E (KWAdmission092.vB092 p r) t) := by
  have hA := uA_admissible092 p hp r hr hm
  have hB := uB_admissible092 p hp r hr hm
  have hC := vA_admissible092 p hp r hr hm
  have hD := vB_admissible092 p hp r hr hm
  exact ⟨⟨hA, hB, hC, hD⟩,
    KWFamilyI091.familyI_profile_nonneg091 hA,
    KWFamilyI091.familyI_profile_nonneg091 hB,
    KWFamilyI091.familyI_profile_nonneg091 hC,
    KWFamilyI091.familyI_profile_nonneg091 hD⟩

end KWFamilyIActual092
