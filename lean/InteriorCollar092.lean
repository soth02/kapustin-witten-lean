/-
Packet 092 lane A: ACTUAL interior C1 regularity and the ACTUAL common collar
for the four frozen family-I selector profiles.

The only hypotheses anywhere in this file are `PairCore084 p` (the two accepted
`SliceCore` clauses of the original pair) and, for the collar, `0 < r`.  No
pole-vanishing, no mode hypothesis, no assumed bound, no assumed sign.

Route:
* interior C1  = accepted `KWTraceInterior070.traceProfile070_contDiffOn`
                 + accepted `KWGlobal067.contDiffOn_re067 / _im067`;
* collar       = accepted `KWTraceCollar070.traceProfile070_collar`.
Both are applied slotwise and then pushed through the frozen signed selectors of
`KWAdmission092`, whose three coordinate projections are `rfl`.
-/
import FamilyIAdmissionData092
import TraceInterior070
import TraceCollar070
import D1CompactAdmission067

set_option autoImplicit false

noncomputable section

namespace KWLaneA092

open Set
open KWAdmission092
open KWData086
open KWInteger084

/-! ### 0. The three-case eliminator (PI-011/022: no `fin_cases <;> first | exact`). -/

theorem fin3_forall092 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

/-! ### 1. Slotwise interior C1 of the ACTUAL meridian coefficients. -/

theorem uMer_contDiffOn092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (j : Fin 24) :
    ContDiffOn ℝ 1 (fun t => uMer086 p r t j) (Ioo (0 : ℝ) 1) := by
  obtain ⟨hR, hI⟩ := hp
  have htop : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => uMer086 p r t j) (Ioo (0 : ℝ) 1) :=
    KWGlobal067.contDiffOn_re067
      (KWTraceInterior070.traceProfile070_contDiffOn p.1 p.2 hR hI r) j
  exact htop.of_le (by exact_mod_cast le_top)

theorem vMer_contDiffOn092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (j : Fin 24) :
    ContDiffOn ℝ 1 (fun t => vMer086 p r t j) (Ioo (0 : ℝ) 1) := by
  obtain ⟨hR, hI⟩ := hp
  have htop : ContDiffOn ℝ (⊤ : ℕ∞) (fun t => vMer086 p r t j) (Ioo (0 : ℝ) 1) :=
    KWGlobal067.contDiffOn_im067
      (KWTraceInterior070.traceProfile070_contDiffOn p.1 p.2 hR hI r) j
  exact htop.of_le (by exact_mod_cast le_top)

/-! ### 2. The generic selector transfer for C1. -/

theorem selectA_contDiffOn092 {z : ℝ → Fin 24 → ℝ}
    (hz : ∀ j : Fin 24, ContDiffOn ℝ 1 (fun t => z t j) (Ioo (0 : ℝ) 1)) :
    ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => familyA092 z t i) (Ioo (0 : ℝ) 1) := by
  refine fin3_forall092
    (P := fun i => ContDiffOn ℝ 1 (fun t => familyA092 z t i) (Ioo (0 : ℝ) 1)) ?_ ?_ ?_
  · exact hz 18
  · exact ((hz 4).add (hz 8)).div_const 2
  · exact (((hz 10).neg).add (hz 14)).div_const 2

theorem selectB_contDiffOn092 {z : ℝ → Fin 24 → ℝ}
    (hz : ∀ j : Fin 24, ContDiffOn ℝ 1 (fun t => z t j) (Ioo (0 : ℝ) 1)) :
    ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => familyB092 z t i) (Ioo (0 : ℝ) 1) := by
  refine fin3_forall092
    (P := fun i => ContDiffOn ℝ 1 (fun t => familyB092 z t i) (Ioo (0 : ℝ) 1)) ?_ ?_ ?_
  · exact (hz 15).neg
  · exact ((hz 5).sub (hz 7)).div_const 2
  · exact (((hz 11).neg).sub (hz 13)).div_const 2

/-! ### 3. The four required interior C1 statements. -/

theorem uA_contDiffOn092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun t => uA092 p r t i) (Ioo (0 : ℝ) 1) :=
  selectA_contDiffOn092 (fun j => uMer_contDiffOn092 p hp r j) i

theorem uB_contDiffOn092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun t => uB092 p r t i) (Ioo (0 : ℝ) 1) :=
  selectB_contDiffOn092 (fun j => uMer_contDiffOn092 p hp r j) i

theorem vA_contDiffOn092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun t => vA092 p r t i) (Ioo (0 : ℝ) 1) :=
  selectA_contDiffOn092 (fun j => vMer_contDiffOn092 p hp r j) i

theorem vB_contDiffOn092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun t => vB092 p r t i) (Ioo (0 : ℝ) 1) :=
  selectB_contDiffOn092 (fun j => vMer_contDiffOn092 p hp r j) i

/-! ### 4. The generic selector transfer for vanishing. -/

theorem selectA_zero092 {z : ℝ → Fin 24 → ℝ} {t : ℝ}
    (hz : ∀ j : Fin 24, z t j = 0) : ∀ i : Fin 3, familyA092 z t i = 0 := by
  refine fin3_forall092 (P := fun i => familyA092 z t i = 0) ?_ ?_ ?_
  · show familyA092 z t 0 = 0
    rw [familyA092_zero]; exact hz 18
  · show familyA092 z t 1 = 0
    rw [familyA092_one, hz 4, hz 8]; norm_num
  · show familyA092 z t 2 = 0
    rw [familyA092_two, hz 10, hz 14]; norm_num

theorem selectB_zero092 {z : ℝ → Fin 24 → ℝ} {t : ℝ}
    (hz : ∀ j : Fin 24, z t j = 0) : ∀ i : Fin 3, familyB092 z t i = 0 := by
  refine fin3_forall092 (P := fun i => familyB092 z t i = 0) ?_ ?_ ?_
  · show familyB092 z t 0 = 0
    rw [familyB092_zero, hz 15]; norm_num
  · show familyB092 z t 1 = 0
    rw [familyB092_one, hz 5, hz 7]; norm_num
  · show familyB092 z t 2 = 0
    rw [familyB092_two, hz 11, hz 13]; norm_num

/-! ### 5. The ACTUAL common collar. -/

theorem all_collars092 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) δ, ∀ i : Fin 3,
      uA092 p r t i = 0 ∧ uB092 p r t i = 0 ∧
      vA092 p r t i = 0 ∧ vB092 p r t i = 0 := by
  obtain ⟨hR, hI⟩ := hp
  obtain ⟨δ, hδ0, hδ1, hδ⟩ :=
    KWTraceCollar070.traceProfile070_collar p.1 p.2 hR hI r hr
  refine ⟨δ, hδ0, hδ1, ?_⟩
  intro t ht
  have hzero : ∀ j : Fin 24, KWActual070.traceProfile070 p.1 p.2 r t j = 0 :=
    fun j => congrFun (hδ t ht) j
  have hu : ∀ j : Fin 24, uMer086 p r t j = 0 := by
    intro j
    show (KWActual070.traceProfile070 p.1 p.2 r t j).re = 0
    rw [hzero j]; simp
  have hv : ∀ j : Fin 24, vMer086 p r t j = 0 := by
    intro j
    show (KWActual070.traceProfile070 p.1 p.2 r t j).im = 0
    rw [hzero j]; simp
  intro i
  exact ⟨selectA_zero092 hu i, selectB_zero092 hu i,
         selectA_zero092 hv i, selectB_zero092 hv i⟩

end KWLaneA092
