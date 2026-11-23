/-
Packet 093 LANE C — the ACTUAL-domain trace facts for the original 24-coordinate
meridians.

Everything here is about the ORIGINAL objects: the actual complexified angular
trace `KWActual070.traceProfile070` of an actual global-core pair, its two real
meridian coefficient vectors `KWData086.uMer086 / vMer086`, and the accepted
Cartesian cap chart `KWTracePole070.poleChart070`.

Only the ORIGINAL core and radius hypotheses appear.  There is no pole-vanishing
hypothesis, no bound, no mode law, no sign and no integrability statement in this
lane: those are lane A's, lane B's and the parent's business.

The regularity supplied is the ACTUAL infinite-order regularity (`⊤` on the open
interior, `∞` for the cap chart at the pole chart point).  `C¹` would already be
enough for the lane-B estimates, but it is NOT a substitute for the actual smooth
reconstruction evidence, so the full order is kept here.

Contents:

  * `uvMer_contDiffOn093` : every one of the 24 coordinates of BOTH actual
    meridians is smooth on the open interior `Ioo 0 1`;
  * `uvMer_collar093`     : ONE pair/radius-dependent `0 < δ < 1` on whose open
    equatorial collar all 48 real coordinates vanish;
  * `uMer_chart_agree093` / `vMer_chart_agree093` : the actual meridians ARE the
    ray restriction of the frozen 24-coordinate charts `KWHigh093.chartRe093` /
    `chartIm093` (this is what lane B gets instantiated on);
  * `poleCap093`          : the actual smooth cap witness together with its ray
    agreement, i.e. plan clause 5's reconstruction witness.
-/
import HighAdmissionData093
import TraceInterior070
import TraceCollar070

set_option autoImplicit false

noncomputable section

namespace KWHighTrace093

open Set Filter Topology
open KWInteger084
open KWData086
open KWActual070
open KWTracePole070
open KWPole066
open KWZeroPole092
open KWHigh093
open scoped ContDiff

/-! ### 1. Actual smoothness of every meridian coordinate on the open interior. -/

/-- **Lane C, clause 2 of the frozen plan.**  Each of the 24 coordinates of both
ACTUAL meridian coefficient vectors is smooth — infinite order — on the open
interior `Ioo 0 1`.  Only the two `SliceCore` clauses of the original pair are
used; no mode, bound or pole hypothesis appears. -/
theorem uvMer_contDiffOn093 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (i : Fin 24) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => uMer086 p r h i) (Set.Ioo (0 : ℝ) 1) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => vMer086 p r h i) (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨hR, hI⟩ := hp
  have hfull : ContDiffOn ℝ (⊤ : ℕ∞)
      (KWActual070.traceProfile070 p.1 p.2 r) (Set.Ioo (0 : ℝ) 1) :=
    KWTraceInterior070.traceProfile070_contDiffOn p.1 p.2 hR hI r
  have hproj : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun h : ℝ => KWActual070.traceProfile070 p.1 p.2 r h i) (Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_pi.1 hfull i
  exact ⟨Complex.reCLM.contDiff.comp_contDiffOn hproj,
    Complex.imCLM.contDiff.comp_contDiffOn hproj⟩

/-! ### 2. One common equatorial collar for all 48 real coordinates. -/

/-- **Lane C, clause 3 of the frozen plan.**  A SINGLE pair/radius-dependent
`0 < δ < 1` whose open equatorial collar `Ioo 0 δ` kills all 48 real meridian
coordinates at once.  The cutoff genuinely depends on the pair and the radius;
no uniform collar across fields or radii is claimed. -/
theorem uvMer_collar093 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ h ∈ Set.Ioo (0 : ℝ) δ, ∀ i : Fin 24,
      uMer086 p r h i = 0 ∧ vMer086 p r h i = 0 := by
  obtain ⟨hR, hI⟩ := hp
  obtain ⟨δ, hδ0, hδ1, hz⟩ :=
    KWTraceCollar070.traceProfile070_collar p.1 p.2 hR hI r hr
  refine ⟨δ, hδ0, hδ1, ?_⟩
  intro h hh i
  have hzi : KWActual070.traceProfile070 p.1 p.2 r h i = 0 := by
    rw [hz h hh]; rfl
  constructor
  · show (KWActual070.traceProfile070 p.1 p.2 r h i).re = 0
    rw [hzi]; exact Complex.zero_re
  · show (KWActual070.traceProfile070 p.1 p.2 r h i).im = 0
    rw [hzi]; exact Complex.zero_im

/-! ### 3. The actual meridians ARE the ray restriction of the frozen charts. -/

/-- The first actual meridian agrees, coordinatewise on the whole open interior,
with the ray restriction of the frozen real chart `KWHigh093.chartRe093`. -/
theorem uMer_chart_agree093 (p : Pair084) (r h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (i : Fin 24) :
    uMer086 p r h i = chartRe093 p r (s093 h, 0) i := by
  have hray := KWZeroPole092.poleChart_ray092 p r h hh0 hh1
  show (KWActual070.traceProfile070 p.1 p.2 r h i).re
      = (KWTracePole070.poleChart070 p.1 p.2 r (Real.sqrt (1 - h ^ 2), 0) i).re
  rw [hray]

/-- The second actual meridian agrees, coordinatewise on the whole open interior,
with the ray restriction of the frozen imaginary chart `KWHigh093.chartIm093`. -/
theorem vMer_chart_agree093 (p : Pair084) (r h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (i : Fin 24) :
    vMer086 p r h i = chartIm093 p r (s093 h, 0) i := by
  have hray := KWZeroPole092.poleChart_ray092 p r h hh0 hh1
  show (KWActual070.traceProfile070 p.1 p.2 r h i).im
      = (KWTracePole070.poleChart070 p.1 p.2 r (Real.sqrt (1 - h ^ 2), 0) i).im
  rw [hray]

/-! ### 4. The actual smooth cap witness and its ray agreement. -/

/-- **Lane C, clause 5 witness of the frozen plan.**  The accepted Cartesian cap
chart of the ACTUAL field is smooth at the pole chart point — infinite order, the
genuine smooth reconstruction of the original field — and its zero-angle ray IS
the actual meridian trace profile on the whole open interior. -/
theorem poleCap093 (p : Pair084) (hp : PairCore084 p) (r : ℝ) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (KWTracePole070.poleChart070 p.1 p.2 r) (0, 0) ∧
    ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      KWTracePole070.poleChart070 p.1 p.2 r (s093 h, 0)
        = KWActual070.traceProfile070 p.1 p.2 r h := by
  obtain ⟨hR, hI⟩ := hp
  refine ⟨KWTracePole070.contDiffAt_poleChart070 p.1 p.2 hR hI r, ?_⟩
  intro h hh
  exact KWZeroPole092.poleChart_ray092 p r h hh.1 hh.2

end KWHighTrace093

#check @KWHighTrace093.uvMer_contDiffOn093
#check @KWHighTrace093.uvMer_collar093
#check @KWHighTrace093.uMer_chart_agree093
#check @KWHighTrace093.vMer_chart_agree093
#check @KWHighTrace093.poleCap093
#print axioms KWHighTrace093.uvMer_contDiffOn093
#print axioms KWHighTrace093.uvMer_collar093
#print axioms KWHighTrace093.uMer_chart_agree093
#print axioms KWHighTrace093.vMer_chart_agree093
#print axioms KWHighTrace093.poleCap093
