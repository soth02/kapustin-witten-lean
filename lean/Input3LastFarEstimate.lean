import Input3NearEstimatesComplete
import Input3MovingFarIntegrability
import Input3N2PhysicalTransfer

open MeasureTheory KWTargetPerturbation Input3PhysicalKernel Input3Shell
open Input3SourceCutoffs Input3ImageData KWFprime255 MWLitSmoothCutoffAdmissibility1197
open MWLitL8CshellLeanTwin1192 MWLitCpackElaboration1201
set_option autoImplicit false
noncomputable section
namespace Input3LastFarEstimate

/-- The scalar inequality for the actual far matrix rows on close evaluation pairs. -/
def Movement (ζ : ℝ → ℝ) (ε D : ℝ) : Prop :=
  ∀ (i : Fin 5) (p p' : Point), p ∈ KWMW272.Slab → p' ∈ KWMW272.Slab →
    0 < rT p p' → rT p p' ≤ ε * p 3 →
    (∫ q, ‖far ζ i p q-far ζ i p' q‖ ∂sourceMeasure) ≤ D*(rT p p'/p 3)^(1/3:ℝ)

/-- A bound at any fixed positive relative radius controls all pairs required by 920. -/
theorem far_of_movement {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ)
    {ε D : ℝ} (hε : 0<ε) (H : Movement ζ ε D) : ∃ B : ℝ, FarMoments ζ B := by
  obtain ⟨B,hB,H1⟩ := Input3EntireFarMoment.first hζ
  obtain ⟨C,hC,H2⟩ := Input3MovingFarIntegrability.pairs hζ
  let t := ε^(1/3:ℝ)
  have ht : 0<t := Real.rpow_pos_of_pos hε _
  let K := max B (max D (2*C/t))
  have hKB : B ≤ K := le_max_left ..
  have hKD : D ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hKC : 2*C/t ≤ K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,hB.le.trans hKB,?_⟩
  intro i p hp
  refine ⟨⟨(H1 i p hp).1,(H1 i p hp).2.trans hKB⟩,?_⟩
  intro p' hp' hr _
  obtain ⟨hi,hb⟩ := H2 i p p' hp hp'
  have hrp : 0 < rT p p'/p 3 := div_pos hr hp.1
  have ha : 0 ≤ (rT p p'/p 3)^(1/3:ℝ) := Real.rpow_nonneg hrp.le _
  refine ⟨hi,?_⟩
  by_cases hsmall : rT p p' ≤ ε*p 3
  · exact (H i p p' hp hp' hr hsmall).trans (mul_le_mul_of_nonneg_right hKD ha)
  · have hc : t ≤ (rT p p'/p 3)^(1/3:ℝ) :=
      Real.rpow_le_rpow hε.le ((le_div_iff₀ hp.1).mpr (lt_of_not_ge hsmall).le) (by norm_num)
    exact hb.trans (((div_le_iff₀ ht).mp hKC).trans (mul_le_mul_of_nonneg_left hc (hB.le.trans hKB)))

/-- The five physical 920 action estimates and 1192 original finite inverse bound now
require just the scalar moving-point estimate, for one fixed cutoff. -/
theorem physical_bounds {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ)
    {ε D : ℝ} (hε : 0<ε) (H : Movement ζ ε D) :
    ∃ C : ℝ, 0≤C ∧ L8PropShell1192 (5*‖Cpack1201‖*C) ∧
      ∀ (F : Point → KWFmu370.St), ContinuousOn F KWMW272.Slab → KWGraph545.PeriodicInterior 0 F →
        ChartBdd F → ∀ i : Fin 5, ChartBdd (action i F) ∧ NN (action i F) ≤ C*NN F := by
  obtain ⟨A,hN⟩ := Input3NearSlope.complete hζ
  obtain ⟨B,hF⟩ := far_of_movement hζ hε H
  refine ⟨16768*A+8*Input3N2.constant A+78*B+86*Sspec,?_,Input3N2.l8_of_size_slope_far hζ hN hF,?_⟩
  · have hA := hN.1
    have hB := hF.1
    have hS : 0≤Sspec := MWLitSpectralMassBounds155.sspecOf_nonneg _
    unfold Input3N2.constant
    positivity
  · exact fun F hc hp hb i => Input3N2.c5_of_size_slope_far hζ hN hF F hc hp hb i

theorem finite_bound {ε D : ℝ} (hε : 0<ε) (H : Movement zeta1197 ε D) :
    ∃ C : ℝ, 0 ≤ C ∧ L8PropShell1192 C := by
  obtain ⟨C,hC,hL,_⟩ := physical_bounds zeta1197_admissible hε H
  exact ⟨_,by positivity,hL⟩

end Input3LastFarEstimate
