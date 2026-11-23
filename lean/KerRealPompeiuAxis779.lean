import AnalyticShapes713
import Mathlib.Analysis.Calculus.MeanValue

/-! First, strictly weaker steps of the literal A7.PompeiuZero obligation.
No assertion of the closed target is made in this partial module. -/
set_option autoImplicit false
noncomputable section

namespace KerRealStep5RowA7PompeiuZero779
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation MeasureTheory Set
open scoped ContDiff ENNReal Topology

theorem divisor_at_root (d : Data) (x y : ℝ) (hx : x ^ 2 = d.a ^ 2) :
    polyP d ![x, 0, y] = 0 ∧ polyQ ![x, 0, y] = 0 := by
  simp [polyP, polyQ, hx]

theorem divisor_at_strands (d : Data) (y : ℝ) :
    (polyP d ![d.a, 0, y] = 0 ∧ polyQ ![d.a, 0, y] = 0) ∧
    (polyP d ![-d.a, 0, y] = 0 ∧ polyQ ![-d.a, 0, y] = 0) := by
  constructor
  · exact divisor_at_root d d.a y rfl
  · exact divisor_at_root d (-d.a) y (by ring)

theorem divisor_nonmember (d : Data) (ha : 0 < d.a) (y : ℝ) :
    polyP d ![0, 0, y] ≠ 0 := by
  simp only [polyP, Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow (by decide : 2 ≠ 0),
    sub_zero, zero_sub, neg_ne_zero]
  exact pow_ne_zero 2 (ne_of_gt ha)

theorem conjugateProduct_at_root (d : Data) (m : PairValue) (x y : ℝ)
    (hx : x ^ 2 = d.a ^ 2) : conjugateProduct d m ![x, 0, y] = 0 := by
  obtain ⟨hP, hQ⟩ := divisor_at_root d x y hx
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [conjugateProduct, hP, hQ]

theorem vertical_at_root (d : Data) (weight : SpatialPoint → ℝ)
    (b K : SpatialPoint → PairValue)
    (hv : ∀ z ∈ spatialH,
      pairDerivative b 2 z = (Real.sqrt 2 * (weight z)⁻¹) • conjugateProduct d (K z) z)
    (x y : ℝ) (hx : x ^ 2 = d.a ^ 2) (hy : 0 < y) :
    pairDerivative b 2 ![x, 0, y] = 0 := by
  rw [hv _ (by simpa [spatialH] using hy), conjugateProduct_at_root d _ x y hx, smul_zero]

theorem vertical_component_eq (b : SpatialPoint → PairValue) (x y : ℝ) (k : Fin 2) :
    pairDerivative b 2 ![x, 0, y] k = deriv (fun s : ℝ => b ![x, 0, s] k) y := by
  simp only [pairDerivative, spatialCoordDeriv]
  change deriv (fun s => b (Function.update ![x, 0, y] 2 s) k) y =
    deriv (fun s : ℝ => b ![x, 0, s] k) y
  congr 1
  funext s
  congr 2
  ext j
  fin_cases j <;> simp

theorem axis_const_of_vertical (d : Data) (weight : SpatialPoint → ℝ)
    (b K : SpatialPoint → PairValue) (hb : PairSmooth b)
    (hv : ∀ z ∈ spatialH,
      pairDerivative b 2 z = (Real.sqrt 2 * (weight z)⁻¹) • conjugateProduct d (K z) z)
    (x : ℝ) (hx : x ^ 2 = d.a ^ 2) (y t : ℝ) (hy : 0 < y) (ht : 0 < t) :
    b ![x, 0, y] = b ![x, 0, t] := by
  have hH : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)
  have hcurve : Differentiable ℝ (fun s : ℝ => (![x, 0, s] : SpatialPoint)) := by
    apply differentiable_pi.mpr
    intro j
    fin_cases j
    · simpa using (differentiable_const x : Differentiable ℝ (fun _ : ℝ => x))
    · simpa using (differentiable_const (0 : ℝ) : Differentiable ℝ (fun _ : ℝ => (0 : ℝ)))
    · simpa using (differentiable_id : Differentiable ℝ (fun s : ℝ => s))
  apply PiLp.ext
  intro k
  have hf : DifferentiableOn ℝ (fun s : ℝ => b ![x, 0, s] k) (Ioi 0) := by
    intro s hs
    have hsH : (![x, 0, s] : SpatialPoint) ∈ spatialH := by simpa [spatialH] using hs
    have hd : DifferentiableAt ℝ b ![x, 0, s] :=
      (hb.contDiffAt (hH.mem_nhds hsH)).differentiableAt (by simp)
    exact (((PiLp.proj 2 (fun _ : Fin 2 => ℝ) k).differentiableAt.comp _ hd).comp s
      (hcurve s)).differentiableWithinAt
  have hzero : (Ioi (0 : ℝ)).EqOn (deriv (fun s : ℝ => b ![x, 0, s] k)) 0 := by
    intro s hs
    have hz := congrArg (fun v : PairValue => v k) (vertical_at_root d weight b K hv x s hx hs)
    simpa only [vertical_component_eq, PiLp.zero_apply] using hz
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected hf hzero hy ht

theorem strands_constant (d : Data) (weight : SpatialPoint → ℝ)
    (b K : SpatialPoint → PairValue) (hb : PairSmooth b)
    (hv : ∀ z ∈ spatialH,
      pairDerivative b 2 z = (Real.sqrt 2 * (weight z)⁻¹) • conjugateProduct d (K z) z)
    (y t : ℝ) (hy : 0 < y) (ht : 0 < t) :
    b ![d.a, 0, y] = b ![d.a, 0, t] ∧ b ![-d.a, 0, y] = b ![-d.a, 0, t] := by
  constructor
  · exact axis_const_of_vertical d weight b K hb hv d.a rfl y t hy ht
  · exact axis_const_of_vertical d weight b K hb hv (-d.a) (by ring) y t hy ht

theorem horizontal_complex (d : Data) (weight : SpatialPoint → ℝ)
    (b c : SpatialPoint → PairValue) (z : SpatialPoint)
    (h : pairDerivative b 0 z 0 + pairDerivative b 1 z 1 =
        Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 1 - polyQ z * c z 0) ∧
      pairDerivative b 0 z 1 - pairDerivative b 1 z 0 =
        -Real.sqrt 2 * (weight z)⁻¹ * (polyP d z * c z 0 + polyQ z * c z 1)) :
    (pairDerivative b 0 z 0 + pairDerivative b 1 z 1 : ℂ) +
        Complex.I * (pairDerivative b 0 z 1 - pairDerivative b 1 z 0 : ℝ) =
      (Real.sqrt 2 * (weight z)⁻¹ : ℝ) *
        ((polyP d z : ℂ) - Complex.I * (polyQ z : ℂ)) *
        ((c z 1 : ℂ) - Complex.I * (c z 0 : ℂ)) := by
  apply Complex.ext <;> simp <;> nlinarith [h.1, h.2]

theorem conjugate_polynomial_factor (d : Data) (z : SpatialPoint) :
    (polyP d z : ℂ) - Complex.I * (polyQ z : ℂ) =
      ((z 0 : ℂ) - Complex.I * (z 1 : ℂ) - (d.a : ℂ)) *
      ((z 0 : ℂ) - Complex.I * (z 1 : ℂ) + (d.a : ℂ)) := by
  apply Complex.ext <;> simp [polyP, polyQ, pow_two] <;> ring

theorem strandRadius_pos (a : ℝ) (z : SpatialPoint) (hz : z ∈ spatialH) :
    0 < strandRadius a z := by
  apply Real.sqrt_pos.mpr
  have hy : 0 < z 2 := hz
  nlinarith [sq_nonneg (z 0 - a), sq_nonneg (z 1), sq_pos_of_pos hy]

theorem weight_pos (a M : ℝ) (weight : SpatialPoint → ℝ)
    (hw : WeightBound a M weight) (z : SpatialPoint) (hz : z ∈ spatialH) :
    0 < weight z := by
  exact lt_of_lt_of_le
    (mul_pos (mul_pos (mul_pos (Real.exp_pos _) hz) (strandRadius_pos a z hz))
      (strandRadius_pos (-a) z hz)) (hw.2.2 z hz).1

noncomputable def modelWeight (a : ℝ) (z : SpatialPoint) : ℝ :=
  z 2 * strandRadius a z * strandRadius (-a) z

theorem modelWeight_bound (a : ℝ) : WeightBound a 0 (modelWeight a) := by
  have hc : Continuous (modelWeight a) := by
    unfold modelWeight strandRadius
    fun_prop
  refine ⟨le_rfl, hc.aestronglyMeasurable, ?_⟩
  intro z hz
  simp [modelWeight]

theorem modelWeight_boundary (a x w : ℝ) : modelWeight a ![x, w, 0] = 0 := by
  simp [modelWeight]

theorem modelWeight_interior (a : ℝ) (z : SpatialPoint) (hz : z ∈ spatialH) :
    0 < modelWeight a z := weight_pos a 0 _ (modelWeight_bound a) z hz

end KerRealStep5RowA7PompeiuZero779
