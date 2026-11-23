import KerRealVerticalPrimitive1010
import KerRealPrimitiveCompactContinuity1008
import KerRealOddFourRawSystem907
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealDefectVerticalConstancy1014

noncomputable def defectTest1908 (d : Data) (f : Field) (φ : (Fin 2 → ℝ) → ℝ) (y : ℝ) : ℝ :=
  -(∫ (q : Fin 2 → ℝ), psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![s,q 1]) (q 0)
       + psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![q 0,s]) (q 1))
  - ∫ (q : Fin 2 → ℝ), weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q
noncomputable def defectTest2908 (d : Data) (f : Field) (φ : (Fin 2 → ℝ) → ℝ) (y : ℝ) : ℝ :=
  -(∫ (q : Fin 2 → ℝ), psi d f ![q 0,q 1,y] 0 * deriv (fun s => φ ![q 0,s]) (q 1)
       - psi d f ![q 0,q 1,y] 1 * deriv (fun s => φ ![s,q 1]) (q 0))
  - ∫ (q : Fin 2 → ℝ), weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q

/-! ### Coordinate bookkeeping -/

/-- A one-coordinate update of a point of `Fin n → ℝ` computes the Fréchet derivative on the
corresponding standard basis vector. -/
theorem fderiv_single_eq_deriv1014 {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hF : DifferentiableAt ℝ F x) (j : Fin n) :
    fderiv ℝ F x (Pi.single j 1) = deriv (fun t => F (Function.update x j t)) (x j) := by
  have h2 : HasFDerivAt F (fderiv ℝ F x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))).deriv.symm

theorem fibre_point_continuous1014 (t : ℝ) :
    Continuous (fun q : Fin 2 → ℝ => (![q 0, q 1, t] : SpatialPoint)) :=
  (continuous_apply 0).matrixVecCons
    ((continuous_apply 1).matrixVecCons (continuous_const.matrixVecCons continuous_const))

theorem fibre_point_contDiff1014 (t : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Fin 2 → ℝ => (![q 0, q 1, t] : SpatialPoint)) := by
  refine contDiff_pi.2 (fun i => ?_)
  fin_cases i
  · exact contDiff_apply ℝ ℝ (0 : Fin 2)
  · exact contDiff_apply ℝ ℝ (1 : Fin 2)
  · exact contDiff_const

theorem update0_fibre1014 (q : Fin 2 → ℝ) (y s : ℝ) :
    (![Function.update q 0 s 0, Function.update q 0 s 1, y] : SpatialPoint) =
      Function.update (![q 0, q 1, y] : SpatialPoint) 0 s := by
  ext i; fin_cases i <;> rfl

theorem update1_fibre1014 (q : Fin 2 → ℝ) (y s : ℝ) :
    (![Function.update q 1 s 0, Function.update q 1 s 1, y] : SpatialPoint) =
      Function.update (![q 0, q 1, y] : SpatialPoint) 1 s := by
  ext i; fin_cases i <;> rfl

theorem update2_fibre1014 (q : Fin 2 → ℝ) (t s : ℝ) :
    (![q 0, q 1, s] : SpatialPoint) = Function.update (![q 0, q 1, t] : SpatialPoint) 2 s := by
  ext i; fin_cases i <;> rfl

/-- The literal horizontal partial derivatives of the test are the Fréchet derivative applied to
the standard basis vectors. -/
theorem test_dx1014 (φ : (Fin 2 → ℝ) → ℝ) (hφ : Differentiable ℝ φ) (q : Fin 2 → ℝ) :
    deriv (fun s => φ ![s, q 1]) (q 0) = fderiv ℝ φ q (Pi.single 0 1) := by
  rw [fderiv_single_eq_deriv1014 φ q (hφ q) 0]
  congr 1; funext s; congr 1; ext i; fin_cases i <;> rfl

theorem test_dw1014 (φ : (Fin 2 → ℝ) → ℝ) (hφ : Differentiable ℝ φ) (q : Fin 2 → ℝ) :
    deriv (fun s => φ ![q 0, s]) (q 1) = fderiv ℝ φ q (Pi.single 1 1) := by
  rw [fderiv_single_eq_deriv1014 φ q (hφ q) 1]
  congr 1; funext s; congr 1; ext i; fin_cases i <;> rfl

/-- On the open half-space, `spatialCoordDeriv` is the Fréchet derivative on a basis vector. -/
theorem scd_eq_fderiv1014 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (z : SpatialPoint) (hz : z ∈ spatialH)
    (j : Fin 3) :
    spatialCoordDeriv G z j = fderiv ℝ G z (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ G z :=
    (hG.contDiffAt (KerRealOddFourCurrent902.spatialH_open.mem_nhds hz)).differentiableAt
      (by simp)
  rw [fderiv_single_eq_deriv1014 G z hd j]
  exact (KerRealOddFourCurrent902.coord_hasDeriv G hG z hz j).deriv.symm

/-- Horizontal Fréchet derivative of a smooth half-space function restricted to height `y > 0`. -/
theorem horiz_fderiv1014 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (y : ℝ) (hy : 0 < y)
    (q : Fin 2 → ℝ) (j : Fin 2) :
    fderiv ℝ (fun q : Fin 2 → ℝ => G ![q 0, q 1, y]) q (Pi.single j 1) =
      spatialCoordDeriv G ![q 0, q 1, y] j.castSucc := by
  have hH : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Fin 2 → ℝ => G ![q 0, q 1, y]) :=
    hG.comp_contDiff (fibre_point_contDiff1014 y) (fun q => (show (0 : ℝ) < y from hy))
  rw [fderiv_single_eq_deriv1014 _ q ((hH.differentiable (by simp)) q) j]
  have hz : (![q 0, q 1, y] : SpatialPoint) ∈ spatialH := (show (0 : ℝ) < y from hy)
  have hc := KerRealOddFourCurrent902.coord_hasDeriv G hG _ hz j.castSucc
  fin_cases j
  · have e : (fun t => G ![Function.update q 0 t 0, Function.update q 0 t 1, y]) =
        (fun t => G (Function.update (![q 0, q 1, y] : SpatialPoint) 0 t)) := by
      funext t; rw [update0_fibre1014]
    show deriv (fun t => G ![Function.update q 0 t 0, Function.update q 0 t 1, y]) (q 0) = _
    rw [e]; exact hc.deriv
  · have e : (fun t => G ![Function.update q 1 t 0, Function.update q 1 t 1, y]) =
        (fun t => G (Function.update (![q 0, q 1, y] : SpatialPoint) 1 t)) := by
      funext t; rw [update1_fibre1014]
    show deriv (fun t => G ![Function.update q 1 t 0, Function.update q 1 t 1, y]) (q 1) = _
    rw [e]; exact hc.deriv

/-- Vertical derivative of a smooth half-space function along `s ↦ (q, s)` at `t > 0`. -/
theorem vert_hasDeriv1014 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (q : Fin 2 → ℝ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => G ![q 0, q 1, s]) (spatialCoordDeriv G ![q 0, q 1, t] 2) t := by
  have hz : (![q 0, q 1, t] : SpatialPoint) ∈ spatialH := (show (0 : ℝ) < t from ht)
  have hc := KerRealOddFourCurrent902.coord_hasDeriv G hG _ hz 2
  have e : (fun s => G (Function.update (![q 0, q 1, t] : SpatialPoint) 2 s)) =
      (fun s => G ![q 0, q 1, s]) := by
    funext s; rw [← update2_fibre1014]
  rw [e] at hc
  exact hc

theorem scd_continuousOn1014 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH) (j : Fin 3) :
    ContinuousOn (fun z => spatialCoordDeriv G z j) spatialH := by
  have hc : ContinuousOn (fun z => fderiv ℝ G z (Pi.single j 1)) spatialH :=
    (hG.continuousOn_fderiv_of_isOpen KerRealOddFourCurrent902.spatialH_open (by simp)).clm_apply
      continuousOn_const
  exact hc.congr (fun z hz => scd_eq_fderiv1014 G hG z hz j)

/-! ### Differentiation under the horizontal integral -/

theorem fibre_integrable1014 (Φ : SpatialPoint → ℝ) (hΦ : ContinuousOn Φ spatialH)
    (a : (Fin 2 → ℝ) → ℝ) (ha : Continuous a) (hac : HasCompactSupport a) (t : ℝ) (ht : 0 < t) :
    Integrable (fun q : Fin 2 → ℝ => Φ ![q 0, q 1, t] * a q) := by
  have hc : Continuous (fun q : Fin 2 → ℝ => Φ ![q 0, q 1, t]) :=
    hΦ.comp_continuous (fibre_point_continuous1014 t) (fun q => (show (0 : ℝ) < t from ht))
  exact (hc.mul ha).integrable_of_hasCompactSupport hac.mul_left

/-- Generic compact-test parametric derivative at a positive base height. -/
theorem param_hasDerivAt1014 (Φ Φ' : SpatialPoint → ℝ) (hΦ : ContinuousOn Φ spatialH)
    (hΦ' : ContinuousOn Φ' spatialH)
    (hd : ∀ q : Fin 2 → ℝ, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => Φ ![q 0, q 1, s]) (Φ' ![q 0, q 1, t]) t)
    (a : (Fin 2 → ℝ) → ℝ) (ha : Continuous a) (hac : HasCompactSupport a)
    (y0 : ℝ) (hy0 : 0 < y0) :
    HasDerivAt (fun t => ∫ q : Fin 2 → ℝ, Φ ![q 0, q 1, t] * a q)
      (∫ q : Fin 2 → ℝ, Φ' ![q 0, q 1, y0] * a q) y0 := by
  let P : (Fin 2 → ℝ) × ℝ → SpatialPoint := fun p => ![p.1 0, p.1 1, p.2]
  have hPc : Continuous P :=
    ((continuous_apply 0).comp continuous_fst).matrixVecCons
      (((continuous_apply 1).comp continuous_fst).matrixVecCons
        (continuous_snd.matrixVecCons continuous_const))
  let S : Set SpatialPoint := P '' (tsupport a ×ˢ Icc (y0 / 2) (2 * y0))
  have hS : IsCompact S := (hac.isCompact.prod isCompact_Icc).image hPc
  have hSH : S ⊆ spatialH := by
    rintro _ ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    show (0 : ℝ) < t
    linarith [ht.1]
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hΦ'.mono hSH)
  have hball : ∀ t ∈ Metric.ball y0 (y0 / 2), 0 < t ∧ t ∈ Icc (y0 / 2) (2 * y0) := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by linarith, by constructor <;> linarith⟩
  have hai : Integrable a := ha.integrable_of_hasCompactSupport hac
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t q => Φ ![q 0, q 1, t] * a q)
    (F' := fun t q => Φ' ![q 0, q 1, t] * a q)
    (bound := fun q => M * ‖a q‖) (half_pos hy0) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Ioi_mem_nhds hy0] with t ht
    exact (fibre_integrable1014 Φ hΦ a ha hac t ht).aestronglyMeasurable
  · exact fibre_integrable1014 Φ hΦ a ha hac y0 hy0
  · exact (fibre_integrable1014 Φ' hΦ' a ha hac y0 hy0).aestronglyMeasurable
  · refine MeasureTheory.ae_of_all _ (fun q t ht => ?_)
    obtain ⟨_, htI⟩ := hball t ht
    by_cases hq : q ∈ tsupport a
    · have hmem : P (q, t) ∈ S := ⟨(q, t), ⟨hq, htI⟩, rfl⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _ hmem) (norm_nonneg _)
    · have h0 : a q = 0 := image_eq_zero_of_nmem_tsupport hq
      simp [h0]
  · exact hai.norm.const_mul M
  · exact MeasureTheory.ae_of_all _ (fun q t ht => (hd q t (hball t ht).1).mul_const (a q))

/-! ### Smoothness of the actual coefficients -/

theorem weight_contDiffOn1014 (d : Data) (hs : KWMinimumTarget.ScalarData d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (weight d) spatialH := by
  have hsm : ContDiffOn ℝ (∞ : WithTop ℕ∞) d.scalar KWMinimumTarget.scalarHalfSpace := hs.1
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => (z 0, z 1, z 2)) :=
    (contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).prodMk (contDiff_apply ℝ ℝ (2 : Fin 3)))
  have hmap : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => d.scalar (z 0, z 1, z 2))
      spatialH :=
    hsm.comp hc.contDiffOn (fun z hz => hz)
  have e : weight d = fun z => Real.exp (d.scalar (z 0, z 1, z 2)) :=
    funext (KerRealEveryFibreInterval1003.weight_eq1003 d)
  rw [e]
  exact Real.contDiff_exp.comp_contDiffOn hmap

theorem co_contDiffOn1014 (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (k : ℕ) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (co 3 k f) spatialH := by
  show ContDiffOn ℝ (∞ : WithTop ℕ∞)
    (fun z => @inner ℝ FieldValue _ (f z) ((sectorBasis 3)[k]?.getD 0)) spatialH
  exact hf.inner (𝕜 := ℝ) contDiffOn_const

theorem wco_contDiffOn1014 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (k : ℕ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => weight d z * co 3 k f z) spatialH :=
  (weight_contDiffOn1014 d hs).mul (co_contDiffOn1014 f hf k)

/-- Product rule for `spatialCoordDeriv` of `weight * co`, with the weight derivative from 902. -/
theorem scd_wco1014 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (k : ℕ) (z : SpatialPoint)
    (hz : z ∈ spatialH) (j : Fin 3) :
    spatialCoordDeriv (fun z => weight d z * co 3 k f z) z j =
      weight d z * (KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z) * co 3 k f z
        + spatialCoordDeriv (co 3 k f) z j) := by
  have hw := KerRealOddFourCurrent902.coord_hasDeriv (weight d) (weight_contDiffOn1014 d hs) z hz j
  have hc := KerRealOddFourCurrent902.coord_hasDeriv (co 3 k f) (co_contDiffOn1014 f hf k) z hz j
  have hp := KerRealOddFourCurrent902.coord_hasDeriv _ (wco_contDiffOn1014 d hs f hf k) z hz j
  have hm := hw.mul hc
  simp only [Function.update_eq_self] at hm
  rw [hp.unique hm, KerRealOddFourCurrent902.weight_coord d (weight_contDiffOn1014 d hs) z hz j]
  ring

/-- The two signed pointwise cancellations, from the original kernel equation via 907. -/
theorem pointwise_cancel1014 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) (z : SpatialPoint)
    (hz : z ∈ spatialH) :
    spatialCoordDeriv (fun z => weight d z * co 3 2 f z) z 0
        - spatialCoordDeriv (fun z => weight d z * co 3 3 f z) z 1
        = spatialCoordDeriv (fun z => weight d z * co 3 0 f z) z 2 ∧
    spatialCoordDeriv (fun z => weight d z * co 3 2 f z) z 1
        + spatialCoordDeriv (fun z => weight d z * co 3 3 f z) z 0
        = spatialCoordDeriv (fun z => weight d z * co 3 1 f z) z 2 := by
  have hr := (KerRealOddFourRawSystem907.hpt_eq_zero_iff_residuals d f z).1 (hker z hz)
  have h3 : spatialCoordDeriv (co 3 0 f) z 2 - spatialCoordDeriv (co 3 2 f) z 0
      + spatialCoordDeriv (co 3 3 f) z 1
      + KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z) * co 3 0 f z
      - KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z) * co 3 2 f z
      + KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z) * co 3 3 f z = 0 := hr 3
  have h2 : spatialCoordDeriv (co 3 1 f) z 2 - spatialCoordDeriv (co 3 2 f) z 1
      - spatialCoordDeriv (co 3 3 f) z 0
      + KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z) * co 3 1 f z
      - KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z) * co 3 2 f z
      - KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z) * co 3 3 f z = 0 := hr 2
  simp only [scd_wco1014 d hs f hf _ z hz]
  constructor
  · linear_combination (-(weight d z)) * h3
  · linear_combination (-(weight d z)) * h2

/-! ### Vertical derivatives of the primitive components -/

theorem psi_comp_hasDeriv1014 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) (k : Fin 2)
    (q : Fin 2 → ℝ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => psi d f ![q 0, q 1, s] k)
      ((weight d ![q 0, q 1, t] •
        pair (co 3 2 f ![q 0, q 1, t]) (-co 3 3 f ![q 0, q 1, t])) k) t :=
  (EuclideanSpace.proj k : PairValue →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (KerRealVerticalPrimitive1010.psi_liftHeight_hasDerivAt1010 d hs f hf hE hker
      ![q 0, q 1, t] (show (0 : ℝ) < t from ht))

theorem smul_pair0_1014 (c a b : ℝ) : (c • pair a b : PairValue) 0 = c * a := rfl
theorem smul_pair1_1014 (c a b : ℝ) : (c • pair a b : PairValue) 1 = c * b := rfl

theorem psi_component_continuousOn1014 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) (k : Fin 2) :
    ContinuousOn (fun z => psi d f z k) spatialH :=
  (EuclideanSpace.proj k : PairValue →L[ℝ] ℝ).continuous.comp_continuousOn
    ((KerRealPrimitiveCompactContinuity1008.literal_primitive_continuous908
      d hs f hf hE hker).1.mono (fun z (hz : (0 : ℝ) < z 2) => le_of_lt hz))

/-! ### The paired derivatives -/

/-- Horizontal integration by parts for `G(·,y) * ∂_j φ`, `G` smooth on the half-space, `y > 0`. -/
theorem ibp1014 (G : SpatialPoint → ℝ) (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (y : ℝ) (hy : 0 < y) (j : Fin 2) :
    ∫ q : Fin 2 → ℝ, G ![q 0, q 1, y] * fderiv ℝ φ q (Pi.single j 1) =
      -∫ q : Fin 2 → ℝ, spatialCoordDeriv G ![q 0, q 1, y] j.castSucc * φ q := by
  have hH : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Fin 2 → ℝ => G ![q 0, q 1, y]) :=
    hG.comp_contDiff (fibre_point_contDiff1014 y) (fun q => (show (0 : ℝ) < y from hy))
  have hφd : Continuous (fun q => fderiv ℝ φ q (Pi.single j 1)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφdc : HasCompactSupport (fun q => fderiv ℝ φ q (Pi.single j 1)) :=
    (hφc.fderiv (𝕜 := ℝ)).mono' (fun q hq => by
      have : fderiv ℝ φ q ≠ 0 := fun h0 => hq (by simp [h0])
      exact subset_tsupport _ this)
  have hHd : Continuous (fun q => fderiv ℝ (fun q : Fin 2 → ℝ => G ![q 0, q 1, y]) q
      (Pi.single j 1)) :=
    (hH.continuous_fderiv (by simp)).clm_apply continuous_const
  have e : ∀ q : Fin 2 → ℝ, fderiv ℝ (fun q : Fin 2 → ℝ => G ![q 0, q 1, y]) q (Pi.single j 1) =
      spatialCoordDeriv G ![q 0, q 1, y] j.castSucc :=
    fun q => horiz_fderiv1014 G hG y hy q j
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hHd.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    ((hH.continuous.mul hφd).integrable_of_hasCompactSupport hφdc.mul_left)
    ((hH.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (hH.differentiable (by simp)) (hφ.differentiable (by simp))]
  simp only [e]

theorem test_deriv_props1014 (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (j : Fin 2) :
    Continuous (fun q => fderiv ℝ φ q (Pi.single j 1)) ∧
      HasCompactSupport (fun q => fderiv ℝ φ q (Pi.single j 1)) :=
  ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const,
    (hφc.fderiv (𝕜 := ℝ)).mono' (fun q hq => by
      have : fderiv ℝ φ q ≠ 0 := fun h0 => hq (by simp [h0])
      exact subset_tsupport _ this)⟩

theorem ibp_negD1014 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (y : ℝ) (hy : 0 < y) (j : Fin 2) :
    (∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * -co 3 3 f ![q 0,q 1,y] *
        fderiv ℝ φ q (Pi.single j 1)) =
      ∫ q : Fin 2 → ℝ, spatialCoordDeriv (fun z => weight d z * co 3 3 f z) ![q 0,q 1,y]
        j.castSucc * φ q := by
  have h : (∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 3 f ![q 0,q 1,y] *
        fderiv ℝ φ q (Pi.single j 1)) =
      -∫ q : Fin 2 → ℝ, spatialCoordDeriv (fun z => weight d z * co 3 3 f z) ![q 0,q 1,y]
        j.castSucc * φ q :=
    ibp1014 _ (wco_contDiffOn1014 d hs f hf 3) φ hφ hφc y hy j
  have e : (fun q : Fin 2 → ℝ => weight d ![q 0,q 1,y] * -co 3 3 f ![q 0,q 1,y] *
        fderiv ℝ φ q (Pi.single j 1)) =
      fun q => -(weight d ![q 0,q 1,y] * co 3 3 f ![q 0,q 1,y] *
        fderiv ℝ φ q (Pi.single j 1)) := by
    funext q; ring
  rw [e, integral_neg, h, neg_neg]

/-- Pair first, then differentiate: both literal primitive pairings at a positive height. -/
theorem psi_pair_hasDeriv1014 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (a b : (Fin 2 → ℝ) → ℝ) (ha : Continuous a) (hac : HasCompactSupport a)
    (hb : Continuous b) (hbc : HasCompactSupport b) (y0 : ℝ) (hy0 : 0 < y0) :
    HasDerivAt (fun t => ∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,t] 0 * a q
          + psi d f ![q 0,q 1,t] 1 * b q)
      ((∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * co 3 2 f ![q 0,q 1,y0] * a q)
        + ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * -co 3 3 f ![q 0,q 1,y0] * b q) y0 ∧
    HasDerivAt (fun t => ∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,t] 0 * a q
          - psi d f ![q 0,q 1,t] 1 * b q)
      ((∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * co 3 2 f ![q 0,q 1,y0] * a q)
        - ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * -co 3 3 f ![q 0,q 1,y0] * b q) y0 := by
  have c0 := psi_component_continuousOn1014 d hs f hf hE hker 0
  have c1 := psi_component_continuousOn1014 d hs f hf hE hker 1
  have hw := KerRealEveryFibreInterval1003.weight_continuousOn1003 d hs
  have h0 : HasDerivAt (fun t => ∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,t] 0 * a q)
      (∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * co 3 2 f ![q 0,q 1,y0] * a q) y0 :=
    param_hasDerivAt1014 (fun z => psi d f z 0) (fun z => weight d z * co 3 2 f z) c0
      (hw.mul (KerRealEveryFibreInterval1003.co_continuousOn1003 f hf 3 2))
      (fun q t ht => psi_comp_hasDeriv1014 d hs f hf hE hker 0 q t ht) a ha hac y0 hy0
  have h1 : HasDerivAt (fun t => ∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,t] 1 * b q)
      (∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * -co 3 3 f ![q 0,q 1,y0] * b q) y0 :=
    param_hasDerivAt1014 (fun z => psi d f z 1) (fun z => weight d z * -co 3 3 f z) c1
      (hw.mul (KerRealEveryFibreInterval1003.co_continuousOn1003 f hf 3 3).neg)
      (fun q t ht => psi_comp_hasDeriv1014 d hs f hf hE hker 1 q t ht) b hb hbc y0 hy0
  have ev : ∀ᶠ t in 𝓝 y0, 0 < t := Ioi_mem_nhds hy0
  constructor
  · refine (h0.add h1).congr_of_eventuallyEq ?_
    filter_upwards [ev] with t ht
    exact integral_add (fibre_integrable1014 _ c0 a ha hac t ht)
      (fibre_integrable1014 _ c1 b hb hbc t ht)
  · refine (h0.sub h1).congr_of_eventuallyEq ?_
    filter_upwards [ev] with t ht
    exact integral_sub (fibre_integrable1014 _ c0 a ha hac t ht)
      (fibre_integrable1014 _ c1 b hb hbc t ht)

theorem defect_test_vertical908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∀ y : ℝ, 0 < y →
      HasDerivAt (defectTest1908 d f φ) 0 y ∧
      HasDerivAt (defectTest2908 d f φ) 0 y := by
  intro y0 hy0
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  obtain ⟨hx, hxc⟩ := test_deriv_props1014 φ hφ hφc 0
  obtain ⟨hw', hwc⟩ := test_deriv_props1014 φ hφ hφc 1
  have hP := psi_pair_hasDeriv1014 d hs f hf hE hker (fun q => fderiv ℝ φ q (Pi.single 0 1))
    (fun q => fderiv ℝ φ q (Pi.single 1 1)) hx hxc hw' hwc y0 hy0
  have hQ := psi_pair_hasDeriv1014 d hs f hf hE hker (fun q => fderiv ℝ φ q (Pi.single 1 1))
    (fun q => fderiv ℝ φ q (Pi.single 0 1)) hw' hwc hx hxc y0 hy0
  have hGA := wco_contDiffOn1014 d hs f hf 0
  have hGB := wco_contDiffOn1014 d hs f hf 1
  have hGC := wco_contDiffOn1014 d hs f hf 2
  have hGD := wco_contDiffOn1014 d hs f hf 3
  have hA : HasDerivAt
      (fun t => ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,t] * co 3 0 f ![q 0,q 1,t] * φ q)
      (∫ q : Fin 2 → ℝ, spatialCoordDeriv (fun z => weight d z * co 3 0 f z) ![q 0,q 1,y0] 2
        * φ q) y0 :=
    param_hasDerivAt1014 _ _ hGA.continuousOn (scd_continuousOn1014 _ hGA 2)
      (fun q t ht => vert_hasDeriv1014 _ hGA q t ht) φ hφ.continuous hφc y0 hy0
  have hB : HasDerivAt
      (fun t => ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,t] * co 3 1 f ![q 0,q 1,t] * φ q)
      (∫ q : Fin 2 → ℝ, spatialCoordDeriv (fun z => weight d z * co 3 1 f z) ![q 0,q 1,y0] 2
        * φ q) y0 :=
    param_hasDerivAt1014 _ _ hGB.continuousOn (scd_continuousOn1014 _ hGB 2)
      (fun q t ht => vert_hasDeriv1014 _ hGB q t ht) φ hφ.continuous hφc y0 hy0
  have iC0 : (∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * co 3 2 f ![q 0,q 1,y0] *
        fderiv ℝ φ q (Pi.single 0 1)) =
      -∫ q : Fin 2 → ℝ, spatialCoordDeriv (fun z => weight d z * co 3 2 f z) ![q 0,q 1,y0] 0
        * φ q :=
    ibp1014 _ hGC φ hφ hφc y0 hy0 0
  have iC1 : (∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * co 3 2 f ![q 0,q 1,y0] *
        fderiv ℝ φ q (Pi.single 1 1)) =
      -∫ q : Fin 2 → ℝ, spatialCoordDeriv (fun z => weight d z * co 3 2 f z) ![q 0,q 1,y0] 1
        * φ q :=
    ibp1014 _ hGC φ hφ hφc y0 hy0 1
  have iD0 : (∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * -co 3 3 f ![q 0,q 1,y0] *
        fderiv ℝ φ q (Pi.single 0 1)) =
      ∫ q : Fin 2 → ℝ, spatialCoordDeriv (fun z => weight d z * co 3 3 f z) ![q 0,q 1,y0] 0
        * φ q :=
    ibp_negD1014 d hs f hf φ hφ hφc y0 hy0 0
  have iD1 : (∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y0] * -co 3 3 f ![q 0,q 1,y0] *
        fderiv ℝ φ q (Pi.single 1 1)) =
      ∫ q : Fin 2 → ℝ, spatialCoordDeriv (fun z => weight d z * co 3 3 f z) ![q 0,q 1,y0] 1
        * φ q :=
    ibp_negD1014 d hs f hf φ hφ hφc y0 hy0 1
  have int : ∀ G : SpatialPoint → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH → ∀ j : Fin 3,
      Integrable (fun q : Fin 2 → ℝ => spatialCoordDeriv G ![q 0,q 1,y0] j * φ q) :=
    fun G hG j => fibre_integrable1014 (fun z => spatialCoordDeriv G z j)
      (scd_continuousOn1014 G hG j) φ hφ.continuous hφc y0 hy0
  have hz : ∀ q : Fin 2 → ℝ, (![q 0,q 1,y0] : SpatialPoint) ∈ spatialH :=
    fun q => (show (0 : ℝ) < y0 from hy0)
  have eA : (∫ q : Fin 2 → ℝ,
        spatialCoordDeriv (fun z => weight d z * co 3 0 f z) ![q 0,q 1,y0] 2 * φ q) =
      (∫ q : Fin 2 → ℝ,
        spatialCoordDeriv (fun z => weight d z * co 3 2 f z) ![q 0,q 1,y0] 0 * φ q) -
      ∫ q : Fin 2 → ℝ,
        spatialCoordDeriv (fun z => weight d z * co 3 3 f z) ![q 0,q 1,y0] 1 * φ q := by
    rw [← integral_sub (int _ hGC 0) (int _ hGD 1)]
    congr 1; funext q
    rw [← (pointwise_cancel1014 d hs f hf hker _ (hz q)).1]; ring
  have eB : (∫ q : Fin 2 → ℝ,
        spatialCoordDeriv (fun z => weight d z * co 3 1 f z) ![q 0,q 1,y0] 2 * φ q) =
      (∫ q : Fin 2 → ℝ,
        spatialCoordDeriv (fun z => weight d z * co 3 2 f z) ![q 0,q 1,y0] 1 * φ q) +
      ∫ q : Fin 2 → ℝ,
        spatialCoordDeriv (fun z => weight d z * co 3 3 f z) ![q 0,q 1,y0] 0 * φ q := by
    rw [← integral_add (int _ hGC 1) (int _ hGD 0)]
    congr 1; funext q
    rw [← (pointwise_cancel1014 d hs f hf hker _ (hz q)).2]; ring
  constructor
  · have e1 : defectTest1908 d f φ = fun y =>
        -(∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * fderiv ℝ φ q (Pi.single 0 1)
          + psi d f ![q 0,q 1,y] 1 * fderiv ℝ φ q (Pi.single 1 1))
        - ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 0 f ![q 0,q 1,y] * φ q := by
      funext y
      unfold defectTest1908
      simp only [test_dx1014 φ hφd, test_dw1014 φ hφd]
    rw [e1]
    refine (hP.1.neg.sub hA).congr_deriv ?_
    beta_reduce
    rw [iC0, iD1, eA]; ring
  · have e2 : defectTest2908 d f φ = fun y =>
        -(∫ q : Fin 2 → ℝ, psi d f ![q 0,q 1,y] 0 * fderiv ℝ φ q (Pi.single 1 1)
          - psi d f ![q 0,q 1,y] 1 * fderiv ℝ φ q (Pi.single 0 1))
        - ∫ q : Fin 2 → ℝ, weight d ![q 0,q 1,y] * co 3 1 f ![q 0,q 1,y] * φ q := by
      funext y
      unfold defectTest2908
      simp only [test_dx1014 φ hφd, test_dw1014 φ hφd]
    rw [e2]
    refine (hQ.2.neg.sub hB).congr_deriv ?_
    beta_reduce
    rw [iC1, iD0, eB]; ring

end KerRealDefectVerticalConstancy1014
