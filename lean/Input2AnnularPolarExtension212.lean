import Input2AnnularPolarWeighted210
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2AnnularPolarExtension212
theorem annular_polar_extension_memLp
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (c r0 r1 : ℝ) (hc : c = d.a ∨ c = -d.a)
    (hr0 : 0 < r0) (hr01 : r0 < r1)
    (hsep : r1 < 2 * |d.a| ∨ d.a = 0) :
  let sigma : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
  MemLp
    (fun z : ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
      if r0 < z.1 ∧ z.1 < r1 then
        Real.sqrt (z.1 /
            (z.2 : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) •
          (((u : Carrier muX) : X3 → CValue)
            (fun j : Fin 3 =>
              (if j = 0 then c else 0) +
                z.1 * (z.2 : EuclideanSpace ℝ (Fin 3)) j))
      else 0)
    2 ((volume : Measure ℝ).prod sigma) := by
  intro sigma
  -- accepted 875 supplier at the same telescope (sphere-first, restricted positive ray)
  have h875 :=
    Input2AnnularPolarWeighted210.annular_polar_weighted_memLp d hs u c r0 r1 hc hr0 hr01 hsep
  let Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let Ray := Set.Ioi (0 : ℝ)
  let S : Set ℝ := Set.Ioo r0 r1
  let A : Set Ray := {r : Ray | r0 < (r : ℝ) ∧ (r : ℝ) < r1}
  let ν : Measure Ray := (Measure.volumeIoiPow 0).restrict A
  let G : ℝ × Sphere3 → CValue := fun z =>
    Real.sqrt (z.1 / (z.2 : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) •
      (((u : Carrier muX) : X3 → CValue)
        (fun j : Fin 3 =>
          (if j = 0 then c else 0) + z.1 * (z.2 : EuclideanSpace ℝ (Fin 3)) j))
  -- the radial density of `volumeIoiPow 0` is `1`
  have hpow : Measure.volumeIoiPow 0 = Measure.comap Subtype.val (volume : Measure ℝ) := by
    simp [Measure.volumeIoiPow]
  -- inclusion pushforward of the restricted positive-ray measure is real volume on `Ioo r0 r1`
  have hA : A = (Subtype.val : Ray → ℝ) ⁻¹' S := by
    ext r
    simp [A, S]
  have hmapν : ν.map (Subtype.val : Ray → ℝ) = (volume : Measure ℝ).restrict S := by
    have hν : ν = (Measure.volumeIoiPow 0).restrict ((Subtype.val : Ray → ℝ) ⁻¹' S) := by
      simp only [ν, hA]
    rw [hν, ← Measure.restrict_map measurable_subtype_coe measurableSet_Ioo, hpow,
      map_comap_subtype_coe measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioo]
    congr 1
    exact Set.inter_eq_left.2 (fun x hx => lt_trans hr0 hx.1)
  -- swap factors: sphere-first to radial-first
  have h2 := MemLp.comp_of_map
    (f := (Prod.swap : Ray × Sphere3 → Sphere3 × Ray)) (μ := ν.prod sigma)
    (by rw [Measure.prod_swap]; exact h875) measurable_swap.aemeasurable
  -- transfer along the radial inclusion
  have he : MeasurableEmbedding (Prod.map (Subtype.val : Ray → ℝ) (id : Sphere3 → Sphere3)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id
  have hmap : ((volume : Measure ℝ).restrict S).prod sigma =
      Measure.map (Prod.map (Subtype.val : Ray → ℝ) (id : Sphere3 → Sphere3)) (ν.prod sigma) := by
    rw [← Measure.map_prod_map ν sigma measurable_subtype_coe measurable_id, Measure.map_id, hmapν]
  have h3 : MemLp G 2 (((volume : Measure ℝ).restrict S).prod sigma) := by
    rw [hmap, he.memLp_map_measure_iff]
    exact h2
  -- product restriction and zero extension
  have hres : ((volume : Measure ℝ).prod sigma).restrict (S ×ˢ Set.univ) =
      ((volume : Measure ℝ).restrict S).prod sigma := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have h4 : MemLp ((S ×ˢ (Set.univ : Set Sphere3)).indicator G) 2
      ((volume : Measure ℝ).prod sigma) := by
    rw [memLp_indicator_iff_restrict (measurableSet_Ioo.prod MeasurableSet.univ), hres]
    exact h3
  convert h4 using 1
  funext z
  by_cases hz : r0 < z.1 ∧ z.1 < r1
  · rw [if_pos hz, Set.indicator_of_mem (by simpa [S] using hz)]
  · rw [if_neg hz, Set.indicator_of_not_mem (by simpa [S] using hz)]
end Input2AnnularPolarExtension212
