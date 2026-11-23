import AnalyticShapes713
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The flux step with the actual primitive-square integrability supplied as
an explicit standard hypothesis. This does not certify the closed A9 row.
No HardyPrimitive or other 713 A-row is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KerRealStep5HardyPrimitiveFlux751
open KWSequential713 KWA3StaticSlices KWA3SliceMeasure MeasureTheory Filter Set
open KWA3SliceCore KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports KWTargetApproximation
open scoped ENNReal Topology

theorem norm_height_recover {n : ℕ} (P : SpatialPoint → EuclideanSpace ℝ (Fin n))
    (k : ℕ) {z : SpatialPoint} (hz : 0 < z 2) :
    ‖P z‖ = (z 2)^k * ‖heightDivide k P z‖ := by
  simp only [heightDivide, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (pow_pos hz k)]
  field_simp

/-- Pointwise estimate on any region whose height is at most twice its scale. -/
theorem thin_bound {n : ℕ} (P V : SpatialPoint → EuclideanSpace ℝ (Fin n))
    (A : SpatialPoint → ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {z : SpatialPoint} (hz : 0 < z 2) (hy : z 2 ≤ 2*t)
    (hJ : A z ≤ ‖P z‖ * ‖V z‖) :
    t⁻¹ * A z ≤ 8 * (‖heightDivide 2 P z‖ * ‖heightDivide 1 V z‖) := by
  rw [norm_height_recover P 2 hz, norm_height_recover V 1 hz] at hJ
  have hpow : (z 2)^3 ≤ 8*t^3 := by nlinarith [sq_nonneg (z 2 - 2*t)]
  have ht2 : t^2 ≤ 1 := by nlinarith
  have hcoef : t⁻¹ * (z 2)^3 ≤ 8 := by
    apply (inv_mul_le_iff₀ ht).2
    have : 8*t^3 ≤ 8*t := by nlinarith [mul_nonneg (le_of_lt ht) (sub_nonneg.mpr ht2)]
    simpa only [mul_comm t 8] using hpow.trans this
  calc
    t⁻¹ * A z ≤ t⁻¹ * ((z 2)^2 * ‖heightDivide 2 P z‖ *
        ((z 2)^1 * ‖heightDivide 1 V z‖)) :=
      mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr ht.le)
    _ = (t⁻¹ * (z 2)^3) * (‖heightDivide 2 P z‖ * ‖heightDivide 1 V z‖) := by ring
    _ ≤ 8 * (‖heightDivide 2 P z‖ * ‖heightDivide 1 V z‖) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Generic shrinking-height set lemma. The conclusion is an absolute volume
flux limit, with the same positive one-sided filter as the closed 713 targets. -/
theorem thin_flux {n : ℕ} (P V : SpatialPoint → EuclideanSpace ℝ (Fin n))
    (A : SpatialPoint → ℝ) (S : ℝ → Set SpatialPoint)
    (hS : ∀ t, MeasurableSet (S t))
    (hheight : ∀ t z, z ∈ S t → z 2 ≤ 2*t)
    (hP : MemLp (heightDivide 2 P) 2 spatialMeasure)
    (hV : MemLp (heightDivide 1 V) 2 spatialMeasure)
    (hJ : AEStronglyMeasurable A spatialMeasure) (hpos : ∀ z, 0 ≤ A z)
    (hdom : ∀ᵐ z ∂spatialMeasure, A z ≤ ‖P z‖*‖V z‖) :
    Tendsto (fun t : ℝ => t⁻¹ * ∫ z in S t, A z ∂spatialMeasure)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hp : Integrable (fun z => ‖heightDivide 2 P z‖ * ‖heightDivide 1 V z‖)
      spatialMeasure := hP.norm.integrable_mul hV.norm
  have hz : ∀ᵐ z ∂spatialMeasure, 0 < z 2 :=
    ae_restrict_mem (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  have htpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := spatialMeasure) (l := nhdsWithin 0 (Ioi 0))
    (f := fun _ : SpatialPoint => (0 : ℝ))
    (F := fun t : ℝ => (S t).indicator (fun z => t⁻¹ * A z))
    (fun z => 8 * (‖heightDivide 2 P z‖ * ‖heightDivide 1 V z‖))
    (Eventually.of_forall (fun t => (hJ.const_mul t⁻¹).indicator (hS t)))
    (by
      filter_upwards [htpos, ht1] with t ht ht1
      filter_upwards [hz, hdom] with z hz hdom
      by_cases hs : z ∈ S t
      · rw [Set.indicator_of_mem hs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (hpos z))]
        exact thin_bound P V A ht ht1.le hz (hheight t z hs) hdom
      · simp only [Set.indicator_of_not_mem hs, norm_zero]; positivity)
    (hp.const_mul 8)
    (by
      filter_upwards [hz] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_lt_nhds (half_pos hz)).filter_mono
        (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0)] with t ht
      exact (Set.indicator_of_not_mem (show z ∉ S t from fun hs => by
        have := hheight t z hs; linarith) _).symm)
  simpa only [integral_indicator (hS _), integral_const_mul, integral_zero] using hlim

theorem measurableSet_bottomStrip (t L : ℝ) : MeasurableSet (bottomStrip t L) := by
  have hr : Continuous radius := by unfold radius; fun_prop
  exact (isClosed_le (continuous_const : Continuous (fun _ : SpatialPoint => t))
    (continuous_apply 2)).measurableSet.inter
    ((isClosed_le (continuous_apply 2) (continuous_const : Continuous (fun _ : SpatialPoint => 2*t))).measurableSet.inter
    (isClosed_le hr (continuous_const : Continuous (fun _ : SpatialPoint => 2*L))).measurableSet)

theorem measurableSet_strandShell (d : Data) (j : Fin 2) (t : ℝ) :
    MeasurableSet (strandShell d j t) := by
  have hr : Continuous (fun z : SpatialPoint =>
      Real.sqrt ((z 0-center d j)^2+(z 1)^2+(z 2)^2)) := by fun_prop
  exact (isClosed_le continuous_const hr).measurableSet.inter
    (isClosed_le hr continuous_const).measurableSet

theorem strandShell_height (d : Data) (j : Fin 2) (t : ℝ)
    {z : SpatialPoint} (hz : z ∈ strandShell d j t) : z 2 ≤ 2*t := by
  have h : |z 2| ≤ Real.sqrt ((z 0-center d j)^2+(z 1)^2+(z 2)^2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg (z 0-center d j), sq_nonneg (z 1)])
  exact (le_abs_self _).trans (h.trans hz.2)

/-- Exact A9 conclusion for an actual primitive once its weighted L2 membership
is supplied. A5 must still supply this hypothesis to obtain the closed A9 row. -/
theorem primitiveFlux_of_memLp (d : Data) (n : ℕ)
    (E V : SpatialPoint → EuclideanSpace ℝ (Fin n)) (J : SpatialPoint → CurrentValue)
    (hP : MemLp (heightDivide 2 (primitive E)) 2 spatialMeasure)
    (hV : MemLp (heightDivide 1 V) 2 spatialMeasure)
    (hJ : AEStronglyMeasurable J spatialMeasure)
    (hdom : ∀ᵐ z ∂spatialMeasure, ‖J z‖ ≤ ‖primitive E z‖*‖V z‖) :
    BottomFlux J ∧ StrandFlux d J := by
  constructor
  · intro L _
    have hj2 : AEStronglyMeasurable (fun z => |J z 2|) spatialMeasure :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp_aestronglyMeasurable hJ).norm
    have hd2 : ∀ᵐ z ∂spatialMeasure, |J z 2| ≤ ‖primitive E z‖*‖V z‖ := by
      filter_upwards [hdom] with z hz
      have ha : |J z 2| ≤ ‖J z‖ := by simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (J z) (2 : Fin 3))
      exact ha.trans hz
    exact thin_flux (primitive E) V (fun z => |J z 2|) (fun t => bottomStrip t L)
      (fun t => measurableSet_bottomStrip t L) (fun _ _ hz => hz.2.1)
      hP hV hj2 (fun _ => abs_nonneg _) hd2
  · intro j
    exact thin_flux (primitive E) V (fun z => ‖J z‖) (fun t => strandShell d j t)
      (fun t => measurableSet_strandShell d j t) (fun t _ hz => strandShell_height d j t hz)
      hP hV hJ.norm (fun _ => norm_nonneg _) hdom

end KerRealStep5HardyPrimitiveFlux751
