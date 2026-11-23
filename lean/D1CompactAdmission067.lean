/-
Packet 067, parent module: ACTUAL compact admission of a `D1Spec066` profile.

The only hypothesis is `D1Spec066 ζ`.  Clause 1 (interior smoothness) is turned into the
four coordinatewise continuity facts and the two `HasDerivAt` facts that the ACCEPTED 061/064
compact theorems require, with the derivative slots being the ACTUAL `deriv` of the very
coordinate curves (`ud067`, `vd067` of `GlobalData067`) and no assumed regularity slot.
-/
import GlobalData067

set_option autoImplicit false

namespace KWGlobal067

open KWPole066 KWCompact061 KWDensity055 KWProjector054 KWPicone053
open MeasureTheory intervalIntegral

/-! ### 1. Coordinate smoothness on the open interior. -/

theorem contDiffOn_re067 {ζ : ℝ → Fin 24 → ℂ}
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1)) (i : Fin 24) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun r => u067 ζ r i) (Set.Ioo (0 : ℝ) 1) :=
  Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 hζ i)

theorem contDiffOn_im067 {ζ : ℝ → Fin 24 → ℂ}
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1)) (i : Fin 24) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun r => v067 ζ r i) (Set.Ioo (0 : ℝ) 1) :=
  Complex.imCLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 hζ i)

/-! ### 2. The six admission facts on a compact subinterval. -/

theorem mem_Ioo_of_Icc067 {a b t : ℝ} (ha : 0 < a) (hb : b < 1) (ht : t ∈ Set.Icc a b) :
    t ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩

theorem continuousOn_u067 {ζ : ℝ → Fin 24 → ℂ} {a b : ℝ}
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1)) (ha : 0 < a) (hb : b < 1) (i : Fin 24) :
    ContinuousOn (fun t => u067 ζ t i) (Set.Icc a b) :=
  ((contDiffOn_re067 hζ i).continuousOn).mono
    (fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩)

theorem continuousOn_v067 {ζ : ℝ → Fin 24 → ℂ} {a b : ℝ}
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1)) (ha : 0 < a) (hb : b < 1) (i : Fin 24) :
    ContinuousOn (fun t => v067 ζ t i) (Set.Icc a b) :=
  ((contDiffOn_im067 hζ i).continuousOn).mono
    (fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩)

theorem continuousOn_ud067 {ζ : ℝ → Fin 24 → ℂ} {a b : ℝ}
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1)) (ha : 0 < a) (hb : b < 1) (i : Fin 24) :
    ContinuousOn (fun t => ud067 ζ t i) (Set.Icc a b) :=
  ((contDiffOn_re067 hζ i).continuousOn_deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_top)).mono
    (fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩)

theorem continuousOn_vd067 {ζ : ℝ → Fin 24 → ℂ} {a b : ℝ}
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1)) (ha : 0 < a) (hb : b < 1) (i : Fin 24) :
    ContinuousOn (fun t => vd067 ζ t i) (Set.Icc a b) :=
  ((contDiffOn_im067 hζ i).continuousOn_deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_top)).mono
    (fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩)

theorem hasDerivAt_u067 {ζ : ℝ → Fin 24 → ℂ} {t : ℝ}
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1)) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 24) :
    HasDerivAt (fun r => u067 ζ r i) (ud067 ζ t i) t := by
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => u067 ζ r i) t :=
    (contDiffOn_re067 hζ i).contDiffAt (isOpen_Ioo.mem_nhds ht)
  exact (hcd.differentiableAt (by exact_mod_cast le_top)).hasDerivAt

theorem hasDerivAt_v067 {ζ : ℝ → Fin 24 → ℂ} {t : ℝ}
    (hζ : ContDiffOn ℝ (⊤ : ℕ∞) ζ (Set.Ioo (0 : ℝ) 1)) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 24) :
    HasDerivAt (fun r => v067 ζ r i) (vd067 ζ t i) t := by
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => v067 ζ r i) t :=
    (contDiffOn_im067 hζ i).contDiffAt (isOpen_Ioo.mem_nhds ht)
  exact (hcd.differentiableAt (by exact_mod_cast le_top)).hasDerivAt

/-! ### 3. COMPANION TARGET: the accepted compact identity on the ACTUAL profile. -/

/-- ACTUAL compact integrability of the density of a `D1Spec066` profile. -/
theorem intervalIntegrable_density067 {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (density067 ζ) volume a b :=
  intervalIntegrable_E061 ha hab hb
    (continuousOn_u067 hζ.1 ha hb) (continuousOn_v067 hζ.1 ha hb)
    (continuousOn_ud067 hζ.1 ha hb) (continuousOn_vd067 hζ.1 ha hb)

/-- ACTUAL compact integrability of the shifted integrand of a `D1Spec066` profile. -/
theorem intervalIntegrable_shifted067 {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (shifted067 ζ) volume a b :=
  KWBoundary064.intervalIntegrable_shifted064 ha hab hb
    (continuousOn_u067 hζ.1 ha hb) (continuousOn_v067 hζ.1 ha hb)
    (continuousOn_ud067 hζ.1 ha hb) (continuousOn_vd067 hζ.1 ha hb)

/-- COMPANION TARGET (plan 067).  The accepted 061 shifted compact identity, instantiated on
the ACTUAL real/imaginary coordinate curves of an arbitrary `D1Spec066` profile and their
ACTUAL derivatives.  No regularity or integrability slot is assumed. -/
theorem d1_compact_identity067 {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∫ t in a..b, density067 ζ t
      = (∫ t in a..b, shifted067 ζ t) + (B061 (u067 ζ) (v067 ζ) b - B061 (u067 ζ) (v067 ζ) a) :=
  mode_one_compact_identity061 ha hab hb
    (continuousOn_u067 hζ.1 ha hb) (continuousOn_v067 hζ.1 ha hb)
    (continuousOn_ud067 hζ.1 ha hb) (continuousOn_vd067 hζ.1 ha hb)
    (fun i t ht => hasDerivAt_u067 hζ.1 (mem_Ioo_of_Icc067 ha hb ht) i)
    (fun i t ht => hasDerivAt_v067 hζ.1 (mem_Ioo_of_Icc067 ha hb ht) i)

/-! ### 4. The equatorial collar discharges the LOWER boundary term exactly. -/

/-- On the profile's own open collar the combined boundary expression `B061` vanishes
identically: both the boundary form and every projected square are evaluated at the zero
vector.  This is what makes the lower endpoint of the improper limit cutoff-independent. -/
theorem B061_zero_on_collar067 {ζ : ℝ → Fin 24 → ℂ} {δ : ℝ}
    (hδ : ∀ h ∈ Set.Ioo (0 : ℝ) δ, ζ h = 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) δ) :
    B061 (u067 ζ) (v067 ζ) t = 0 := by
  obtain ⟨hu, hv, -, -⟩ := coords_zero067 hδ ht
  have hw : wCurve061 (u067 ζ) (v067 ζ) t = 0 := by
    show cat055 (u067 ζ t) (v067 ζ t) = 0
    rw [hu, hv, cat055_zero067]
  rw [B061]
  simp [T061, quad055, hw, project054, sqNorm054]

end KWGlobal067

#print axioms KWGlobal067.d1_compact_identity067
#print axioms KWGlobal067.intervalIntegrable_density067
#print axioms KWGlobal067.intervalIntegrable_shifted067
#print axioms KWGlobal067.hasDerivAt_u067
#print axioms KWGlobal067.hasDerivAt_v067
#print axioms KWGlobal067.B061_zero_on_collar067
