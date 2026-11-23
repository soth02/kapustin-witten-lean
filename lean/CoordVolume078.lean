/-
Packet 078 parent lane, part 1: the COORDINATE-VOLUME NORMALISATION.

`E3 = EuclideanSpace ℝ (Fin 3)` carries its actual Haar `volume`.  This module
identifies that measure with Lebesgue product measure on `ℝ × (ℝ × ℝ)` through
the literal pinned equivalences (no `Continuous`-only argument, no assumed
normalisation constant), and evaluates the cone-radius integral

    ∫⁻ q in coneBox078 B, ENNReal.ofReal ((q 0) ^ 2) ∂volume = ofReal (1/3) * volume B,

which is exactly the factor that cancels the `finrank ℝ E3 = 3` multiplier in
`Measure.toSphere_apply'`.  Nothing here mentions the sphere, the chart or a
Jacobian; it is pure coordinate bookkeeping.
-/
import MeasureInterface078

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWHemisphere078

open MeasureTheory Measure Set

/-- The literal measurable identification `E3 ≃ᵐ ℝ × (ℝ × ℝ)` used for Fubini. -/
noncomputable def eqv078 : KWPhysPolar.E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin 3)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))

@[simp] theorem eqv078_apply (q : KWPhysPolar.E3) : eqv078 q = (q 0, (q 1, q 2)) := rfl

/-- `volume` on the ACTUAL Euclidean space is carried to Lebesgue product measure. -/
theorem eqv078_measurePreserving :
    MeasurePreserving eqv078 (volume : Measure KWPhysPolar.E3) volume := by
  have h1 : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin 3))
      (volume : Measure KWPhysPolar.E3) volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (volume : Measure (Fin 3 → ℝ)) volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)
      (volume : Measure (ℝ × (Fin 2 → ℝ))) volume := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod h3
  exact (h1.trans (h2.trans h4))

/-- The cone box over a parameter set `B ⊆ ℝ × ℝ`, as a literal subset of `E3`. -/
def coneBox078 (B : Set (ℝ × ℝ)) : Set KWPhysPolar.E3 :=
  eqv078 ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ B)

theorem mem_coneBox078 (B : Set (ℝ × ℝ)) (q : KWPhysPolar.E3) :
    q ∈ coneBox078 B ↔ (0 < q 0 ∧ q 0 < 1) ∧ (q 1, q 2) ∈ B := Iff.rfl

theorem coneBox078_eq_C078 : coneBox078 D078 = C078 := by
  ext q
  simp only [mem_coneBox078, D078, C078, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Ioo]
  tauto

theorem measurableSet_coneBox078 {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    MeasurableSet (coneBox078 B) :=
  eqv078.measurable (measurableSet_Ioo.prod hB)

/-- `∫₀¹ t² dt = 1/3`, in the `ℝ≥0∞` form actually needed. -/
theorem lintegral_sq_Ioo078 :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ 2) = ENNReal.ofReal (1 / 3) := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0:ℝ) 1)), 0 ≤ t ^ 2 :=
    Filter.Eventually.of_forall fun t => sq_nonneg t
  have hInt : IntegrableOn (fun t : ℝ => t ^ 2) (Set.Ioo (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [integral_pow]
  norm_num

/-- **Coordinate-volume normalisation.**  The cone-radius weight `t²` integrated over
the cone box is exactly `(1/3) ·` the parameter volume. -/
theorem lintegral_coneBox078 {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    ∫⁻ q in coneBox078 B, ENNReal.ofReal ((q 0) ^ 2) ∂(volume : Measure KWPhysPolar.E3)
      = ENNReal.ofReal (1 / 3) * volume B := by
  have hemb : MeasurableEmbedding eqv078 := eqv078.measurableEmbedding
  have hkey := eqv078_measurePreserving.setLIntegral_comp_preimage_emb hemb
      (fun p : ℝ × (ℝ × ℝ) => ENNReal.ofReal (p.1 ^ 2)) (Set.Ioo (0:ℝ) 1 ×ˢ B)
  simp only [eqv078_apply] at hkey
  rw [coneBox078, hkey, MeasureTheory.Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [MeasureTheory.lintegral_prod (fun b : ℝ × (ℝ × ℝ) => ENNReal.ofReal (b.1 ^ 2))
    ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)).aemeasurable)]
  simp only [MeasureTheory.lintegral_const, Measure.restrict_apply_univ]
  rw [MeasureTheory.lintegral_mul_const _
      (show Measurable (fun x : ℝ => ENNReal.ofReal (x ^ 2)) by fun_prop), lintegral_sq_Ioo078]

end KWHemisphere078
