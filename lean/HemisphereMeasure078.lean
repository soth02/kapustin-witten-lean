/-
Packet 078 parent join: the ACTUAL hemisphere chart measure.

`chart_measure078_of` is the full setwise assembly.  It is stated over ARBITRARY
measurable subsets of `E3` (no rectangle/uniqueness shortcut, no equality of
total masses), it uses the literal `Measure.toSphere_apply'` finrank multiplier,
the coordinate-volume normalisation of `CoordVolume078` and the literal
`σplus`-null slice of lane C.  The only inputs it takes as hypotheses are the two
analytic supplier statements owned by lanes A and B: the actual cone derivative
with its determinant, and injectivity together with chart coverage.
-/
import CoordVolume078
import SphereNull078
import ConeJacobian078
import ConeGeometry078

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWHemisphere078

open MeasureTheory Measure Metric Set KWRot076 KWPhysPolar KWAngularCarrier
open scoped Pointwise ENNReal

/-! ## 1. Regularity of the chart -/

theorem continuous_chart078 : Continuous chart078 := by
  have hc : Continuous (fun p : ℝ × ℝ => (fun i : Fin 3 => nrot076 p.1 p.2 i)) := by
    refine continuous_pi fun i => ?_
    match i with
    | 0 =>
      simp only [nrot076_zero]
      exact (Real.continuous_cos.comp continuous_snd).mul
        (Real.continuous_sqrt.comp (by fun_prop))
    | 1 =>
      simp only [nrot076_one]
      exact (Real.continuous_sin.comp continuous_snd).mul
        (Real.continuous_sqrt.comp (by fun_prop))
    | 2 =>
      simp only [nrot076_two]
      exact continuous_fst
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous).comp hc

theorem measurable_chart078 : Measurable chart078 := continuous_chart078.measurable

/-! ## 2. The chart image lands in the open upper hemisphere -/

theorem chart_mem_sphere078 {p : ℝ × ℝ} (hp : p ∈ D078) : ‖chart078 p‖ = 1 :=
  nrot076_norm_eq_one hp.1.1 hp.1.2 p.2

/-- The subtype element carried by a chart parameter. -/
def chartPt078 {p : ℝ × ℝ} (hp : p ∈ D078) : sphere (0 : E3) 1 :=
  ⟨chart078 p, by simpa [mem_sphere_zero_iff_norm] using chart_mem_sphere078 hp⟩

@[simp] theorem chartPt078_coe {p : ℝ × ℝ} (hp : p ∈ D078) :
    ((chartPt078 hp : sphere (0 : E3) 1) : E3) = chart078 p := rfl

theorem chartPt078_mem_Splus {p : ℝ × ℝ} (hp : p ∈ D078) : chartPt078 hp ∈ Splus := by
  show 0 < chart078 p 2
  show 0 < nrot076 p.1 p.2 2
  rw [nrot076_two]
  exact hp.1.1

/-! ## 3. The cone box reconstructs the cone over the chart image -/

theorem cone078_eqv_symm (t : ℝ) (p : ℝ × ℝ) :
    cone078 (eqv078.symm (t, p)) = t • chart078 p := rfl

/-! ## 4. The parent join -/

/-- **The actual hemisphere chart measure**, conditional on the two analytic
supplier statements owned by lanes A and B.  Every other ingredient — the literal
`toSphere` finrank multiplier, the coordinate volume normalisation, the null
slice, measurability and the setwise argument — is discharged here. -/
theorem chart_measure078_of
    (coneDeriv : E3 → (E3 →L[ℝ] E3))
    (hderiv : ∀ q ∈ C078, HasFDerivAt cone078 (coneDeriv q) q)
    (hdet : ∀ q ∈ C078, |(coneDeriv q).det| = (q 0) ^ 2)
    (hinj : Set.InjOn cone078 C078)
    (hcov : ∀ w : sphere (0 : E3) 1, w ∈ Splus →
      ((w : E3) 1 ≠ 0) → ∃ p ∈ D078, chart078 p = (w : E3)) :
    Measure.map (fun p : ℝ × ℝ => nrot076 p.1 p.2)
        ((volume : Measure (ℝ × ℝ)).restrict D078)
      = Measure.map (fun w : sphere (0 : E3) 1 => (w : E3)) σplus := by
  rw [show (fun p : ℝ × ℝ => nrot076 p.1 p.2) = chart078 from rfl,
    show (fun w : sphere (0 : E3) 1 => (w : E3)) = (Subtype.val : sphere (0:E3) 1 → E3) from rfl]
  ext A hA
  rw [Measure.map_apply measurable_chart078 hA,
    Measure.map_apply measurable_subtype_coe hA]
  -- the parameter set and the sphere set
  set B : Set (ℝ × ℝ) := D078 ∩ chart078 ⁻¹' A with hB
  have hBmeas : MeasurableSet B := measurableSet_D078.inter (measurable_chart078 hA)
  set S : Set (sphere (0 : E3) 1) := (Subtype.val ⁻¹' A) ∩ Splus with hS
  have hSmeas : MeasurableSet S := (measurable_subtype_coe hA).inter measurableSet_Splus
  have hLHS : (volume : Measure (ℝ × ℝ)).restrict D078 (chart078 ⁻¹' A) = volume B := by
    rw [Measure.restrict_apply (measurable_chart078 hA), hB, Set.inter_comm]
  have hRHS : σplus (Subtype.val ⁻¹' A) = (volume : Measure E3).toSphere S := by
    rw [σplus, Measure.restrict_apply (measurable_subtype_coe hA)]
  rw [hLHS, hRHS, Measure.toSphere_apply' _ hSmeas]
  -- the two cone sets
  have hsub1 : cone078 '' (coneBox078 B) ⊆ Set.Ioo (0:ℝ) 1 • ((↑) '' S) := by
    rintro x ⟨q, hq, rfl⟩
    obtain ⟨⟨ht0, ht1⟩, hp⟩ := hq
    have hpD : (q 1, q 2) ∈ D078 := hp.1
    refine ⟨q 0, ⟨ht0, ht1⟩, (chartPt078 hpD : E3), ⟨chartPt078 hpD, ⟨hp.2, chartPt078_mem_Splus hpD⟩, rfl⟩, rfl⟩
  have hsub2 : Set.Ioo (0:ℝ) 1 • ((↑) '' S) ⊆
      cone078 '' (coneBox078 B) ∪ (KWLaneC078.hyperplane078 : Set E3) := by
    rintro x ⟨t, ht, y, ⟨w, hw, rfl⟩, rfl⟩
    by_cases hy : (w : E3) 1 = 0
    · refine Or.inr ?_
      show (t • (w : E3)) ∈ (KWLaneC078.hyperplane078 : Set E3)
      rw [SetLike.mem_coe, KWLaneC078.mem_hyperplane078]
      show t * (w : E3) 1 = 0
      rw [hy, mul_zero]
    · obtain ⟨p, hpD, hpw⟩ := hcov w hw.2 hy
      refine Or.inl ⟨eqv078.symm (t, p), ⟨ht, hpD, ?_⟩, ?_⟩
      · show chart078 p ∈ A
        rw [hpw]; exact hw.1
      · rw [cone078_eqv_symm, hpw]
  have hnull : (volume : Measure E3) (KWLaneC078.hyperplane078 : Set E3) = 0 :=
    Measure.addHaar_submodule _ _ KWLaneC078.hyperplane078_ne_top
  have hvol : (volume : Measure E3) (Set.Ioo (0:ℝ) 1 • ((↑) '' S))
      = (volume : Measure E3) (cone078 '' (coneBox078 B)) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    calc (volume : Measure E3) (Set.Ioo (0:ℝ) 1 • ((↑) '' S))
        ≤ (volume : Measure E3)
            (cone078 '' (coneBox078 B) ∪ (KWLaneC078.hyperplane078 : Set E3)) :=
          measure_mono hsub2
      _ ≤ (volume : Measure E3) (cone078 '' (coneBox078 B))
            + (volume : Measure E3) (KWLaneC078.hyperplane078 : Set E3) := measure_union_le _ _
      _ = (volume : Measure E3) (cone078 '' (coneBox078 B)) := by rw [hnull, add_zero]
  -- change of variables on the cone box
  have hboxsub : coneBox078 B ⊆ C078 := by
    rintro q ⟨⟨ht0, ht1⟩, hp⟩
    exact ⟨ht0, ht1, hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2⟩
  have hjac : ∫⁻ q in coneBox078 B, ENNReal.ofReal |(coneDeriv q).det|
      ∂(volume : Measure E3) = (volume : Measure E3) (cone078 '' (coneBox078 B)) :=
    MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image _
      (measurableSet_coneBox078 hBmeas)
      (fun q hq => (hderiv q (hboxsub hq)).hasFDerivWithinAt)
      (hinj.mono hboxsub)
  have hjac2 : ∫⁻ q in coneBox078 B, ENNReal.ofReal ((q 0) ^ 2) ∂(volume : Measure E3)
      = (volume : Measure E3) (cone078 '' (coneBox078 B)) := by
    rw [← hjac]
    refine setLIntegral_congr_fun (measurableSet_coneBox078 hBmeas)
      (Filter.Eventually.of_forall fun q hq => ?_)
    rw [hdet q (hboxsub hq)]
  rw [hvol, ← hjac2, lintegral_coneBox078 hBmeas]
  have hdim : (Module.finrank ℝ E3) = 3 := by simp [finrank_euclideanSpace]
  rw [hdim, ← mul_assoc]
  have h3 : ((3:ℕ) : ℝ≥0∞) * ENNReal.ofReal (1/3 : ℝ) = 1 := by
    rw [show ((3:ℕ) : ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by simp,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [h3, one_mul]

/-- Lane A discharged: the actual cone derivative and its determinant are now supplied by
the compiled `KWLaneA078` module, so only the two GEOMETRIC supplier statements remain. -/
theorem chart_measure078_of_geometry
    (hinj : Set.InjOn cone078 C078)
    (hcov : ∀ w : sphere (0 : E3) 1, w ∈ Splus →
      ((w : E3) 1 ≠ 0) → ∃ p ∈ D078, chart078 p = (w : E3)) :
    Measure.map (fun p : ℝ × ℝ => nrot076 p.1 p.2)
        ((volume : Measure (ℝ × ℝ)).restrict D078)
      = Measure.map (fun w : sphere (0 : E3) 1 => (w : E3)) σplus :=
  chart_measure078_of KWLaneA078.coneDeriv078
    (fun _ hq => KWLaneA078.hasFDerivAt_cone078 hq)
    (fun _ hq => KWLaneA078.abs_det_coneDeriv078 hq) hinj hcov

/-- **Packet 078 primary consumer.**  The ACTUAL upper-hemisphere angular measure,
pushed into `E3`, is exactly the push-forward of ordinary height-by-longitude Lebesgue
measure on `(0,1) × (-π, π)` under the literal chart `(h, φ) ↦ nrot076 h φ`.

No measure-preservation, Jacobian, injectivity, null-set or normalisation premise is
supplied: every one of them is discharged inside this packet.  `σplus` is the literal
`volume.toSphere.restrict Splus` of the accepted chain, `volume` on
`E3 = EuclideanSpace ℝ (Fin 3)` is the actual Haar measure, and the statement holds for
ARBITRARY measurable subsets of `E3`, not merely for rectangles or for total mass. -/
theorem chart_measure078 :
    Measure.map (fun p : ℝ × ℝ => KWRot076.nrot076 p.1 p.2)
        ((volume : Measure (ℝ × ℝ)).restrict
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi))
      = Measure.map (fun w : Metric.sphere (0 : KWPhysPolar.E3) 1 => (w : KWPhysPolar.E3))
          KWAngularCarrier.σplus :=
  chart_measure078_of_geometry KWLaneB078.injOn_cone078
    (fun _ hw hne => KWLaneB078.chart_covers078 hw (Or.inr hne))

end KWHemisphere078
