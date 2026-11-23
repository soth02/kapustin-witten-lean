import BoundaryConclusions
import EnergyFunctionals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace KWTargetCorePower
open MeasureTheory Set Filter
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy
open scoped ENNReal

private def positiveFactor (K b : ℝ) (x : ℝ) : ℝ :=
  (Icc 0 K).indicator (fun t : ℝ => t ^ b) x

private def absoluteFactor (K b : ℝ) (x : ℝ) : ℝ :=
  positiveFactor K b x + positiveFactor K b (-x)

private theorem factor_integrable (K b : ℝ) (hK : 0 ≤ K) (hb : -1 < b) :
    Integrable (absoluteFactor K b) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ b) (Icc 0 K) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hK).mp
      (intervalIntegral.intervalIntegrable_rpow' hb)
  have hg : Integrable (positiveFactor K b) := hi.integrable_indicator measurableSet_Icc
  exact hg.add hg.comp_neg

private theorem factor_eq (K b x : ℝ) (hb : b ≠ 0) (hx : |x| ≤ K) :
    absoluteFactor K b x = |x| ^ b := by
  rcases lt_trichotomy x 0 with h | h | h
  · have hnx : 0 ≤ -x ∧ -x ≤ K := by simpa [abs_of_neg h] using And.intro (le_of_lt (neg_pos.mpr h)) hx
    simp [absoluteFactor,positiveFactor,abs_of_neg h,show ¬(0 ≤ x ∧ x ≤ K) from fun hh => (not_le_of_gt h) hh.1,hnx]
  · subst x
    simp [absoluteFactor,positiveFactor,Real.zero_rpow hb]
  · have hpx : 0 ≤ x ∧ x ≤ K := ⟨h.le,by simpa [abs_of_pos h] using hx⟩
    simp [absoluteFactor,positiveFactor,abs_of_pos h,hpx,not_le_of_gt h]

private theorem factor_nonneg (K b x : ℝ) : 0 ≤ absoluteFactor K b x := by
  unfold absoluteFactor positiveFactor
  apply add_nonneg <;> apply indicator_nonneg <;> intro t ht <;>
    exact Real.rpow_nonneg ht.1 _

/-- Literal bounded four-coordinate box, with the spatial singularity at `(c,0,0)`.
The time coordinate is independently bounded; no bend map is used. -/
def referenceBox (c T L : ℝ) : Set Point :=
  {p | |p 0| ≤ T ∧ |p 1-c| ≤ L ∧ |p 2| ≤ L ∧ |p 3| ≤ L}

private def boxFactor (c T L b : ℝ) : Fin 4 → ℝ → ℝ :=
  ![(Icc (-T) T).indicator (fun _ : ℝ => 1),
    (fun x => absoluteFactor L b (x-c)),
    absoluteFactor L b,absoluteFactor L b]

private def dominator (c T L b : ℝ) (p : Point) : ℝ :=
  ∏ i : Fin 4, boxFactor c T L b i (p i)

private theorem dominator_integrable (c T L b : ℝ)
    (hL : 0 ≤ L) (hb : -1 < b) : Integrable (dominator c T L b) := by
  apply Integrable.fintype_prod
  intro i
  fin_cases i
  · exact (continuousOn_const.integrableOn_Icc (μ := volume)).integrable_indicator measurableSet_Icc
  · exact (factor_integrable L b hL hb).comp_sub_right c
  · exact factor_integrable L b hL hb
  · exact factor_integrable L b hL hb

private theorem dominator_eq (c T L b : ℝ) (hb : b ≠ 0)
    (p : Point) (hp : p∈referenceBox c T L) :
    dominator c T L b p = |p 1-c|^b * |p 2|^b * |p 3|^b := by
  have ht : p 0 ∈ Icc (-T) T := abs_le.mp hp.1
  simp only [dominator,Fin.prod_univ_four]
  change ((Icc (-T) T).indicator (fun _ : ℝ => 1) (p 0)) *
    absoluteFactor L b (p 1-c) * absoluteFactor L b (p 2) *
    absoluteFactor L b (p 3) = _
  rw [indicator_of_mem ht,one_mul]
  rw [factor_eq _ _ _ hb hp.2.1,factor_eq _ _ _ hb hp.2.2.1,
    factor_eq _ _ _ hb hp.2.2.2]

private theorem radius_bounds (d : Data) (j : Fin 2) (p : Point) :
    |p 1-center d j| ≤ distance d j p ∧
    |p 2| ≤ distance d j p ∧ |p 3| ≤ distance d j p := by
  have hs : (distance d j p)^2 = (p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  have hn : 0 ≤ distance d j p := Real.sqrt_nonneg _
  constructor
  · nlinarith [sq_abs (p 1-center d j),sq_nonneg (p 2),sq_nonneg (p 3)]
  constructor
  · nlinarith [sq_abs (p 2),sq_nonneg (p 1-center d j),sq_nonneg (p 3)]
  · nlinarith [sq_abs (p 3),sq_nonneg (p 1-center d j),sq_nonneg (p 2)]

private theorem power_domination (d : Data) (j : Fin 2) (p : Point)
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (h1 : p 1 ≠ center d j) (h2 : p 2 ≠ 0) (h3 : p 3 ≠ 0) :
    distance d j p ^ (-2-2*epsilon) ≤
      |p 1-center d j|^((-2-2*epsilon)/3) *
      |p 2|^((-2-2*epsilon)/3) * |p 3|^((-2-2*epsilon)/3) := by
  let b : ℝ := (-2-2*epsilon)/3
  have hb : b ≤ 0 := by dsimp [b]; linarith
  have hd : 0 < distance d j p :=
    (abs_pos.mpr h3).trans_le (radius_bounds d j p).2.2
  have ha := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr h1))
    (radius_bounds d j p).1 hb
  have hw := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr h2)
    (radius_bounds d j p).2.1 hb
  have hy := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr h3)
    (radius_bounds d j p).2.2 hb
  have hh := mul_le_mul (mul_le_mul ha hw (by positivity) (by positivity)) hy
    (by positivity) (by positivity)
  change distance d j p ^ (-2-2*epsilon) ≤ _
  convert hh using 1
  rw [← Real.rpow_add hd,← Real.rpow_add hd]
  congr 1
  dsimp [b]
  ring

private theorem box_measurable (c T L : ℝ) : MeasurableSet (referenceBox c T L) := by
  unfold referenceBox
  have h0 : Continuous (fun p : Point => |p 0|) := by fun_prop
  have h1 : Continuous (fun p : Point => |p 1-c|) := by fun_prop
  have h2 : Continuous (fun p : Point => |p 2|) := by fun_prop
  have h3 : Continuous (fun p : Point => |p 3|) := by fun_prop
  exact (isClosed_le h0 continuous_const).measurableSet.inter
    ((isClosed_le h1 continuous_const).measurableSet.inter
      ((isClosed_le h2 continuous_const).measurableSet.inter
        (isClosed_le h3 continuous_const).measurableSet))

/-- The three-dimensional singular power is integrable in literal four-dimensional
coordinate volume on a bounded time/spatial box, including the strand axis.
The proof uses actual finite-product volume and integrable one-dimensional powers;
coordinate hyperplanes are removed only by their proved zero volume. -/
theorem box_integrable (d : Data) (j : Fin 2) (epsilon T L : ℝ)
    (he : 0 ≤ epsilon) (he1 : epsilon < 1/2) (hL : 0 ≤ L) :
    IntegrableOn (fun p : Point => distance d j p ^ (-2-2*epsilon))
      (referenceBox (center d j) T L) := by
  let b : ℝ := (-2-2*epsilon)/3
  have hb : -1 < b := by dsimp [b]; linarith
  have hb0 : b ≠ 0 := by dsimp [b]; linarith
  have hm : Measurable (fun p : Point => distance d j p ^ (-2-2*epsilon)) := by
    apply Measurable.pow_const
    unfold distance
    fun_prop
  have h1 : ∀ᵐ p : Point ∂volume, p 1 ≠ center d j := by
    simpa only [volume_pi] using Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) 1 (center d j)
  have h2 : ∀ᵐ p : Point ∂volume, p 2 ≠ 0 := by
    simpa only [volume_pi] using Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) 2 0
  have h3 : ∀ᵐ p : Point ∂volume, p 3 ≠ 0 := by
    simpa only [volume_pi] using Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) 3 0
  have hi : IntegrableOn (dominator (center d j) T L b)
      (referenceBox (center d j) T L) := (dominator_integrable _ _ _ _ hL hb).integrableOn
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (box_measurable (center d j) T L),
    ae_restrict_of_ae h1,ae_restrict_of_ae h2,ae_restrict_of_ae h3] with p hp hp1 hp2 hp3
  have hn : 0 ≤ distance d j p := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn _),
    dominator_eq _ _ _ _ hb0 p hp]
  exact power_domination d j p epsilon he hp1 hp2 hp3

/-- Restricting to the physical open half-space preserves the proved integrability.
`S` can be any subset with bounded reference time and actual Euclidean strand
distance; measurability of `S` is not an assumed Jacobian or integral bound. -/
theorem bounded_core_integrable (d : Data) (j : Fin 2) (epsilon T L : ℝ)
    (he : 0 ≤ epsilon) (he1 : epsilon < 1/2) (hL : 0 ≤ L)
    (S : Set Point) (hS : ∀ p∈S, |p 0| ≤ T ∧ distance d j p ≤ L) :
    IntegrableOn (fun p : Point => distance d j p ^ (-2-2*epsilon)) S halfSpaceMeasure := by
  apply ((box_integrable d j epsilon T L he he1 hL).mono_set ?_).mono_measure
    (show halfSpaceMeasure ≤ volume from Measure.restrict_le_self)
  intro p hp
  have hx := radius_bounds d j p
  exact ⟨(hS p hp).1,hx.1.trans (hS p hp).2,
    hx.2.1.trans (hS p hp).2,hx.2.2.trans (hS p hp).2⟩

/-- The actual nonnegative model density has finite integral. This theorem assumes
no scalar estimate, residual domination, source finiteness, or completion. -/
theorem lintegral_bounded_core (d : Data) (j : Fin 2) (epsilon T L : ℝ)
    (he : 0 ≤ epsilon) (he1 : epsilon < 1/2) (hL : 0 ≤ L)
    (S : Set Point) (hS : ∀ p∈S, |p 0| ≤ T ∧ distance d j p ≤ L) :
    (∫⁻ p in S, ENNReal.ofReal (distance d j p ^ (-2-2*epsilon))
      ∂halfSpaceMeasure) < ⊤ :=
  (bounded_core_integrable d j epsilon T L he he1 hL S hS).lintegral_lt_top

end KWTargetCorePower
