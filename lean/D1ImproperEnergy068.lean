/-
Packet 068, parent module 2: the JOINT improper-energy statement.

`d1_improper_energy_of068` is the exact plan-068 three-clause consumer, conditional only on
the single pole-side estimate `PoleBound068` that the 068 bound lanes supply.  Everything
else is discharged from ACCEPTED results:

  * accepted 067 `d1_compact_identity067` (actual compact identity, actual derivative slots),
  * accepted 067 `B061_zero_on_collar067` (the lower boundary term vanishes on the collar),
  * accepted 066 `d1_boundary_tendsto066` (the upper boundary term tends to 0 at the pole),
  * accepted 063/064 `integrand_nonneg064` (the pointwise sign),
  * parent 068 `intervalIntegrable_shifted_full068` (genuine global integrability).

The conclusion is IMPROPER convergence of the ACTUAL density integrals to a FINITE
nonnegative number, together with genuine interval integrability of the shifted
representative.  It is NOT absolute integrability of the raw density, not a physical energy
identification and not a Fourier normalisation.
-/
import SquareBound068

set_option autoImplicit false

namespace KWGlobal068

open KWGlobal067 KWPole066 KWCompact061 KWProjector054 KWDensity055 KWPicone053
open MeasureTheory intervalIntegral Filter Set

/-- The integral over the collar piece vanishes, so `Q067` is already the integral from any
collar cutoff up to the pole.  Cutoff independence of the improper limit is exactly this. -/
theorem integral_collar_zero068 {ζ : ℝ → Fin 24 → ℂ} {δ : ℝ}
    (hδ : ∀ h ∈ Set.Ioo (0 : ℝ) δ, ζ h = 0) {a : ℝ} (ha0 : 0 < a) (haδ : a < δ) :
    ∫ t in (0 : ℝ)..a, shifted067 ζ t = 0 := by
  have h : ∫ t in (0 : ℝ)..a, shifted067 ζ t = ∫ _t in (0 : ℝ)..a, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    have htmem : t ∈ Set.Ioc (0 : ℝ) a := by rwa [Set.uIoc_of_le ha0.le] at ht
    exact shifted_zero_on_collar067 hδ ⟨htmem.1, lt_of_le_of_lt htmem.2 haδ⟩
  rw [h, intervalIntegral.integral_zero]

/-- `Q067` equals the integral of the shifted integrand from any collar cutoff to the pole. -/
theorem Q067_eq_tail068 {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ) (hpb : PoleBound068 ζ)
    {δ : ℝ} (hδ : ∀ h ∈ Set.Ioo (0 : ℝ) δ, ζ h = 0) {a : ℝ} (ha0 : 0 < a) (haδ : a < δ)
    (ha1 : a < 1) :
    Q067 ζ = ∫ t in a..(1 : ℝ), shifted067 ζ t := by
  have hfull : IntervalIntegrable (shifted067 ζ) volume 0 1 :=
    intervalIntegrable_shifted_full068 hζ hpb
  have h0a : IntervalIntegrable (shifted067 ζ) volume 0 a :=
    hfull.mono_set (by
      rw [Set.uIcc_of_le ha0.le, Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc le_rfl ha1.le)
  have ha1' : IntervalIntegrable (shifted067 ζ) volume a 1 :=
    hfull.mono_set (by
      rw [Set.uIcc_of_le ha1.le, Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc ha0.le le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a ha1'
  rw [integral_collar_zero068 hδ ha0 haδ, zero_add] at hadd
  exact hadd.symm

/-- The truncated integrals of the SHIFTED integrand converge to the tail integral as the
upper cutoff reaches the pole.  This is continuity of the primitive of a genuinely
integrable function, which is why global integrability had to be proved first. -/
theorem tendsto_shifted_primitive068 {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ)
    (hpb : PoleBound068 ζ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun b => ∫ t in a..b, shifted067 ζ t) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (∫ t in a..(1 : ℝ), shifted067 ζ t)) := by
  have hfull : IntervalIntegrable (shifted067 ζ) volume 0 1 :=
    intervalIntegrable_shifted_full068 hζ hpb
  have hia : IntervalIntegrable (shifted067 ζ) volume a 1 :=
    hfull.mono_set (by
      rw [Set.uIcc_of_le ha1.le, Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc ha0.le le_rfl)
  have hIoc : IntegrableOn (shifted067 ζ) (Set.Ioc a 1) volume := by
    have h := hia.def'
    rwa [Set.uIoc_of_le ha1.le] at h
  have hint : IntegrableOn (shifted067 ζ) (Set.uIcc a 1) volume := by
    rw [Set.uIcc_of_le ha1.le]
    exact hIoc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hcont : ContinuousOn (fun x => ∫ t in a..x, shifted067 ζ t) (Set.uIcc a 1) :=
    intervalIntegral.continuousOn_primitive_interval hint
  have hmem : (1 : ℝ) ∈ Set.uIcc a 1 := by
    rw [Set.uIcc_of_le ha1.le]; exact ⟨ha1.le, le_rfl⟩
  have hle : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ nhdsWithin (1 : ℝ) (Set.uIcc a 1) := by
    rw [nhdsWithin_le_iff]
    have h2 : Set.Iio (1 : ℝ) ∩ Set.Ioi a ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
      inter_mem_nhdsWithin _ (Ioi_mem_nhds ha1)
    refine Filter.mem_of_superset h2 ?_
    intro x hx
    rw [Set.uIcc_of_le ha1.le]
    exact ⟨hx.2.le, hx.1.le⟩
  exact (hcont 1 hmem).tendsto.mono_left hle

/-! ### The joint consumer, conditional only on the supplied pole-side bound. -/

/-- PLAN-068 PRIMARY, conditional form.  On the exact frozen domain `D1Spec066`, with the
single pole-side estimate `PoleBound068` supplied by the 068 bound lanes:

  * the accepted shifted integrand is GENUINELY interval integrable on the full range `0..1`;
  * the candidate improper energy `Q067` is nonnegative;
  * the profile has an open equatorial collar on which it vanishes, and for EVERY lower
    cutoff in that collar the ACTUAL density integrals converge to `Q067` as the upper
    cutoff reaches the pole.

The collar is uniform in the cutoff, as the plan requires: one `delta` serves every `a`. -/
theorem d1_improper_energy_of068
    (ζ : ℝ → Fin 24 → ℂ) (hζ : D1Spec066 ζ) (hpb : PoleBound068 ζ) :
    IntervalIntegrable (shifted067 ζ) volume 0 1 ∧
    0 ≤ Q067 ζ ∧
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) delta, ζ t = 0) ∧
      ∀ a ∈ Set.Ioo (0 : ℝ) delta,
        Tendsto (fun b => ∫ t in a..b, density067 ζ t)
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (Q067 ζ)) := by
  refine ⟨intervalIntegrable_shifted_full068 hζ hpb, Q067_nonneg068 ζ, ?_⟩
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := hζ.2.1
  refine ⟨δ, hδ0, hδ1, hδ, ?_⟩
  intro a ha
  obtain ⟨ha0, haδ⟩ := ha
  have ha1 : a < 1 := lt_trans haδ hδ1
  have hQ : Q067 ζ = ∫ t in a..(1 : ℝ), shifted067 ζ t :=
    Q067_eq_tail068 hζ hpb hδ ha0 haδ ha1
  have hB : Tendsto (KWCompact061.B061 (u067 ζ) (v067 ζ))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := d1_boundary_tendsto066 ζ hζ
  have hS := tendsto_shifted_primitive068 hζ hpb ha0 ha1
  have hsum : Tendsto
      (fun b => (∫ t in a..b, shifted067 ζ t) + KWCompact061.B061 (u067 ζ) (v067 ζ) b)
      (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds ((∫ t in a..(1 : ℝ), shifted067 ζ t) + 0)) := hS.add hB
  rw [add_zero, ← hQ] at hsum
  refine Filter.Tendsto.congr' ?_ hsum
  filter_upwards [inter_mem_nhdsWithin (Set.Iio (1 : ℝ)) (Ioi_mem_nhds ha1)] with b hb
  rw [d1_compact_identity067 hζ ha0 hb.2.le hb.1, B061_zero_on_collar067 hδ ⟨ha0, haδ⟩,
    sub_zero]

/-- PLAN-068 PRIMARY, with the pole-side bound reduced to the lane C residual estimate.
`poleBound068` is the AND join of lane A, lane B and this hypothesis. -/
theorem d1_improper_energy_of_residual068
    (ζ : ℝ → Fin 24 → ℂ) (hζ : D1Spec066 ζ)
    (hres : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 1/2 < h → h < 1 → ∀ x : Fin 48 → ℝ,
      |KWCompact061.residualForm061 h x| ≤ KWProjector054.sqNorm054 x * C ∨
      |KWCompact061.residualForm061 h x| ≤ C * KWProjector054.sqNorm054 x) :
    IntervalIntegrable (shifted067 ζ) volume 0 1 ∧
    0 ≤ Q067 ζ ∧
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) delta, ζ t = 0) ∧
      ∀ a ∈ Set.Ioo (0 : ℝ) delta,
        Tendsto (fun b => ∫ t in a..b, density067 ζ t)
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (Q067 ζ)) := by
  obtain ⟨C, hC0, hC⟩ := hres
  refine d1_improper_energy_of068 ζ hζ (poleBound068 ζ hζ ⟨C, hC0, ?_⟩)
  intro h hh0 hh1 x
  rcases hC h hh0 hh1 x with h' | h'
  · rw [mul_comm]; exact h'
  · exact h'

end KWGlobal068

#print axioms KWGlobal068.d1_improper_energy_of068
#print axioms KWGlobal068.d1_improper_energy_of_residual068
