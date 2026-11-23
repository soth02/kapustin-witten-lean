import A3BoundaryDecayControl
import BentSmoothness

noncomputable section
namespace KWA3BoundaryDecayKnotGeometry
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary Set

theorem hemisphere_component_bound (w : Fin 3 → ℝ) (hw : w ∈ hemisphere) (i : Fin 3) :
    |w i| ≤ 1 := by
  have hs := hw.1
  have h0 : |w 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)],
    by nlinarith [sq_nonneg (w 1),sq_nonneg (w 2)]⟩
  have h1 : |w 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (w 0),sq_nonneg (w 2)],
    by nlinarith [sq_nonneg (w 0),sq_nonneg (w 2)]⟩
  have h2 : |w 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)],
    by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]⟩
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

/-- A compact physical window contains the entire open knot hemisphere,
including points approaching its equator. No angular lower bound is assumed. -/
theorem knot_physical_window (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (l u : ℝ) :
    ∃ K : Set BoundaryPoint, IsCompact K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ q ∈ Icc l u ×ˢ hemisphere,
        boundaryPoint (fermiExtension d s j (knotPoint d j r q)) ∈ K := by
  let L : Set BoundaryPoint := Icc ![l,center d j-1,-1] ![u,center d j+1,1]
  have hc : Continuous (fermiMap d s j) :=
    ((KWTargetBentSmoothness.joint_fermi_smooth d hd j).comp
      (contDiff_const.prodMk contDiff_id)).continuous
  refine ⟨fermiMap d s j '' L,(isCompact_Icc).image hc,?_⟩
  intro r hr hr1 q hq
  refine ⟨boundaryPoint (knotPoint d j r q),?_,by ext i; fin_cases i <;> rfl⟩
  have hx := hemisphere_component_bound q.2 hq.2 0
  have hz := hemisphere_component_bound q.2 hq.2 1
  change (∀ i, ![l,center d j-1,-1] i ≤ ![q.1,center d j+r*q.2 0,r*q.2 1] i) ∧
    (∀ i, ![q.1,center d j+r*q.2 0,r*q.2 1] i ≤ ![u,center d j+1,1] i)
  constructor
  · intro i
    fin_cases i
    · exact hq.1.1
    · change center d j-1 ≤ center d j+r*q.2 0
      nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
    · change -1 ≤ r*q.2 1
      nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  · intro i
    fin_cases i
    · exact hq.1.2
    · change center d j+r*q.2 0 ≤ center d j+1
      nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
    · change r*q.2 1 ≤ 1
      nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem fermi_frame_entries (d : Data) (s : Amplitude) (j : Fin 2) (t : ℝ)
    (i a : Fin 4) : |fermiFrame d s j t i a| ≤ 1 := by
  have hpos := KWTargetBentSmoothness.alpha_pos d s j t
  have hsq : (alpha d s j t)^2 = 1+(s j*deriv (d.profile j) t)^2 := by
    exact Real.sq_sqrt (by positivity)
  have h1 : 1 ≤ alpha d s j t := by nlinarith [sq_nonneg (s j*deriv (d.profile j) t)]
  have hi : |(alpha d s j t)⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact (inv_le_one₀ hpos).mpr h1
  have hh : |s j*deriv (d.profile j) t/alpha d s j t| ≤ 1 := by
    rw [abs_div,abs_of_pos hpos,div_le_one hpos]
    apply abs_le.mpr
    constructor <;> nlinarith
  fin_cases i <;> fin_cases a <;> simp [fermiFrame,neg_div,hi,hh]

end KWA3BoundaryDecayKnotGeometry
