/-
Packet 068, parent module 1: GLOBAL interval integrability of the accepted shifted
integrand on the FULL height range `0..1`, and unconditional nonnegativity of `Q067`.

The only mathematical hypotheses are

  * `KWPole066.D1Spec066 ζ` -- the frozen 066 profile domain (interior smoothness, the
    profile's own open equatorial collar, the Cartesian pole chart), and
  * `PoleBound068 ζ` -- a single pole-side bound on the accepted shifted integrand, which
    is exactly what the 068 estimate lanes A/B/C are asked to supply.

Nothing here assumes sector decay, an energy limit, endpoint height smoothness or the
final sign, and nothing here re-proves an accepted 061-067 result.
-/
import D1CompactAdmission067

set_option autoImplicit false

namespace KWGlobal068

open KWGlobal067 KWPole066 KWCompact061 KWProjector054 KWDensity055 KWPicone053
open MeasureTheory intervalIntegral Filter Set

/-- The pole-side estimate the 068 bound lanes supply: the ACCEPTED shifted integrand
`shifted067` is eventually bounded as the height approaches the pole from below.  This is a
statement about the actual integrand, not about independent derivative slots. -/
def PoleBound068 (ζ : ℝ → Fin 24 → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), |shifted067 ζ t| ≤ C

/-! ### 1. Interior continuity of the actual shifted integrand. -/

/-- On every compact subinterval of the interior the actual shifted integrand is continuous.
This is the accepted 061 regrouping of the accepted 054 projected integrand plus `V061`;
no new regularity is assumed. -/
theorem continuousOn_shifted_Icc068 {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ContinuousOn (shifted067 ζ) (Set.Icc a b) := by
  have h := (continuousOn_projected061 ha hab hb
      (continuousOn_u067 hζ.1 ha hb) (continuousOn_v067 hζ.1 ha hb)
      (continuousOn_ud067 hζ.1 ha hb) (continuousOn_vd067 hζ.1 ha hb)).add
    (continuousOn_V061 ha hab hb (continuousOn_u067 hζ.1 ha hb) (continuousOn_v067 hζ.1 ha hb))
  refine h.congr ?_
  intro t _
  exact (regroup061 (u067 ζ) (v067 ζ) (ud067 ζ) (vd067 ζ) t).symm

/-- Hence the actual shifted integrand is continuous on the whole open interior. -/
theorem continuousOn_shifted_Ioo068 {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ) :
    ContinuousOn (shifted067 ζ) (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  have ha : (0 : ℝ) < t / 2 := by linarith
  have hat : t / 2 < t := by linarith
  have htb : t < (t + 1) / 2 := by linarith
  have hb : (t + 1) / 2 < 1 := by linarith
  have hab : t / 2 ≤ (t + 1) / 2 := by linarith
  have hmem : Set.Icc (t / 2) ((t + 1) / 2) ∈ nhds t := Icc_mem_nhds hat htb
  exact ((continuousOn_shifted_Icc068 hζ ha hab hb).continuousAt hmem).continuousWithinAt

/-! ### 2. Unconditional nonnegativity of the candidate improper energy. -/

/-- Almost every point of `Icc 0 1` is an interior point. -/
theorem ae_interior068 :
    ∀ᵐ t : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 < t ∧ t < 1 := by
  have h0 : ((volume : Measure ℝ) {(0 : ℝ)}) = 0 := measure_singleton 0
  have h1 : ((volume : Measure ℝ) {(1 : ℝ)}) = 0 := measure_singleton 1
  have hs : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ 1 := by
    filter_upwards [compl_mem_ae_iff.2 h0, compl_mem_ae_iff.2 h1] with t ht0 ht1
    exact ⟨by simpa using ht0, by simpa using ht1⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hs] with t ht htmem
  exact ⟨lt_of_le_of_ne htmem.1 (Ne.symm ht.1), lt_of_le_of_ne htmem.2 ht.2⟩

/-- `0 ≤ Q067 ζ` for EVERY profile: the accepted 063/064 pointwise sign of the shifted
integrand holds at every interior height, and the two endpoints are a null set.  No
integrability and no domain hypothesis is used. -/
theorem Q067_nonneg068 (ζ : ℝ → Fin 24 → ℂ) : 0 ≤ Q067 ζ := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict (by norm_num) ?_
  filter_upwards [ae_interior068] with t ht
  exact KWBoundary064.integrand_nonneg064 ht.1 ht.2

/-! ### 3. Global interval integrability on the full range. -/

/-- On the profile's own collar the shifted integrand is integrable because it vanishes. -/
theorem intervalIntegrable_collar068 {ζ : ℝ → Fin 24 → ℂ} {δ : ℝ}
    (hδ : ∀ h ∈ Set.Ioo (0 : ℝ) δ, ζ h = 0) {a : ℝ} (ha0 : 0 < a) (haδ : a < δ) :
    IntervalIntegrable (shifted067 ζ) volume 0 a := by
  have hconst : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 a := intervalIntegrable_const
  refine hconst.congr ?_
  show ∀ᵐ t ∂(volume.restrict (Set.uIoc (0 : ℝ) a)), (0 : ℝ) = shifted067 ζ t
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with t ht
  have htmem : t ∈ Set.Ioc (0 : ℝ) a := by rwa [Set.uIoc_of_le ha0.le] at ht
  exact (shifted_zero_on_collar067 hδ ⟨htmem.1, lt_of_le_of_lt htmem.2 haδ⟩).symm

/-- PARENT TARGET 1 (plan 068).  The accepted shifted integrand of a `D1Spec066` profile is
GENUINELY interval integrable on the whole height range `0..1`, given the pole-side bound
supplied by the estimate lanes.  This is analytic integrability, not the totalized value of
Lean's integral notation. -/
theorem intervalIntegrable_shifted_full068 {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ)
    (hpb : PoleBound068 ζ) :
    IntervalIntegrable (shifted067 ζ) volume 0 1 := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := hζ.2.1
  obtain ⟨C, hC⟩ := hpb
  obtain ⟨c, hc1, hcsub⟩ := (mem_nhdsWithin_Iio_iff_exists_Ioo_subset).1 hC
  have hc1' : c < 1 := hc1
  set a : ℝ := δ / 2 with ha_def
  have ha0 : 0 < a := by positivity
  have haδ : a < δ := by simp [ha_def]; linarith
  have ha1 : a < 1 := lt_trans haδ hδ1
  set b : ℝ := max ((c + 1) / 2) ((a + 1) / 2) with hb_def
  have hbc : c < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hba : a < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb1 : b < 1 := max_lt (by linarith) (by linarith)
  have hb0 : 0 < b := lt_trans ha0 hba
  -- piece 1: the collar
  have p1 : IntervalIntegrable (shifted067 ζ) volume 0 a :=
    intervalIntegrable_collar068 hδ ha0 haδ
  -- piece 2: the accepted compact admission
  have p2 : IntervalIntegrable (shifted067 ζ) volume a b :=
    intervalIntegrable_shifted067 hζ ha0 hba.le hb1
  -- piece 3: bounded and measurable up to the pole
  have hsub : Set.Ioo b 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx => ⟨lt_trans hb0 hx.1, hx.2⟩
  have hres : (volume.restrict (Set.Ioo b 1)) = (volume.restrict (Set.Ioc b 1)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hmeas0 : AEStronglyMeasurable (shifted067 ζ) (volume.restrict (Set.Ioo b 1)) :=
    ((continuousOn_shifted_Ioo068 hζ).mono hsub).aestronglyMeasurable measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (shifted067 ζ) (volume.restrict (Set.uIoc b 1)) := by
    rw [Set.uIoc_of_le hb1.le, ← hres]
    exact hmeas0
  have hone : ((volume : Measure ℝ) {(1 : ℝ)}) = 0 := measure_singleton 1
  have p3 : IntervalIntegrable (shifted067 ζ) volume b 1 := by
    refine (intervalIntegrable_const (c := C)).mono_fun' hmeas ?_
    show ∀ᵐ t ∂(volume.restrict (Set.uIoc b 1)), ‖shifted067 ζ t‖ ≤ C
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.2 hone] with t ht htmem
    have htmem' : t ∈ Set.Ioc b 1 := by rwa [Set.uIoc_of_le hb1.le] at htmem
    have htlt : t < 1 := lt_of_le_of_ne htmem'.2 (by simpa using ht)
    have : t ∈ Set.Ioo c 1 := ⟨lt_trans hbc htmem'.1, htlt⟩
    simpa [Real.norm_eq_abs] using hcsub this
  exact (p1.trans p2).trans p3

end KWGlobal068

#print axioms KWGlobal068.continuousOn_shifted_Ioo068
#print axioms KWGlobal068.Q067_nonneg068
#print axioms KWGlobal068.intervalIntegrable_shifted_full068
