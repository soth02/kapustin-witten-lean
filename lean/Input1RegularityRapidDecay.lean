import Input1FourierTestDerivative
import Input1FourierPotentialMoments
import Input1RegularitySymbol
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open MeasureTheory Filter Set
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Input1RegularityFourier

theorem weighted_sum {ι F : Type*} [Fintype ι] [SeminormedAddCommGroup F] {w : ℝ} (hw : 0≤w) (v : ι→F) (b : ι→ℝ)
    (h : ∀ i, w*‖v i‖≤b i) : w*‖∑ i, v i‖≤∑ i,b i := by
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) hw).trans
  rw [Finset.mul_sum];exact Finset.sum_le_sum (fun i _ => h i)

theorem weighted_map {m : ℕ} (A : E m→L[ℝ]E m) {x : E m} {w b : ℝ} (hw : 0≤w) (h : w*‖x‖≤b) :
    w*‖A x‖≤‖A‖*b := by
  apply (mul_le_mul_of_nonneg_left (A.le_opNorm x) hw).trans
  exact (mul_left_comm ..).le.trans (mul_le_mul_of_nonneg_left h (norm_nonneg A))

/-- All continuously parametrized real Fourier moments have rapid decay after any
smooth compact spatial cutoff; the phase offset includes both sine and cosine. -/
theorem rapid {m : ℕ} (A : Fin 3→E m→L[ℝ]E m)
    (hA : ∀ ξ : SpatialPoint, ξ≠0 → Function.Bijective (fun u : E m => ∑ j : Fin 3, ξ j • A j u))
    {V : SpatialPoint→E m→L[ℝ]E m} (hV : ContDiffOn ℝ ∞ V spatialH)
    {f : SpatialPoint→E m} (hf : Local f) (hw : TestWeak A V f) :
    ∀ k : ℕ, ∀ χ : SpatialPoint→ℝ, Test χ → ∃ C : ℝ, 0≤C ∧ ∀ ξ θ,
    (1+‖ξ‖)^k*‖moment f χ ξ θ‖≤C := by
  obtain ⟨L,hL,HL⟩ := Input1RegularitySymbol.estimate A hA
  intro k
  induction k with
  | zero =>
    intro χ hχ
    simpa only [pow_zero,one_mul] using moment_bounded hf hχ
  | succ k ih =>
    intro χ hχ
    obtain ⟨B,hB,HB⟩ := ih χ hχ
    choose D hD HD using (fun j : Fin 3 => ih (dc χ j) (hχ.derivative j))
    choose F hF HF using (fun (i j : Fin m) => ih (fun z => χ z*entry V i j z) (entry_test hV hχ i j))
    let C := (∑ i : Fin m, ∑ j : Fin m, ‖elementary i j‖ * F i j)+(∑ j : Fin 3, ‖A j‖ * D j)
    have hC : 0≤C := by dsimp only [C];exact add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hF i j)) (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hD j))
    refine ⟨B+L*C,add_nonneg hB (mul_nonneg hL.le hC),?_⟩
    intro ξ θ
    let w := (1+‖ξ‖)^k
    let v := moment f χ ξ θ
    let η := θ-Real.pi/2
    have w0 : 0≤w := by dsimp [w];positivity
    have eq := weak_moment hf hw hχ ξ θ
    rw [potential_moment hV hf hχ ξ (θ-Real.pi/2)] at eq
    have h1 : w*‖∑ i : Fin m, ∑ j : Fin m, elementary i j (moment f (fun z => χ z*entry V i j z) ξ η)‖ ≤
        ∑ i : Fin m, ∑ j : Fin m, ‖elementary i j‖*F i j :=
      weighted_sum w0 _ _ (fun i => weighted_sum w0 _ _ (fun j => weighted_map _ w0 (HF i j ξ η)))
    have h2 : w*‖∑ j : Fin 3, A j (moment f (dc χ j) ξ η)‖ ≤ ∑ j : Fin 3, ‖A j‖*D j :=
      weighted_sum w0 _ _ (fun j => weighted_map _ w0 (HD j ξ η))
    have h3 : w*‖∑ j : Fin 3, ξ j • A j v‖≤C := by
      dsimp only [v];rw [eq]
      apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) w0).trans
      rw [mul_add];exact add_le_add h1 h2
    have ha := mul_le_mul_of_nonneg_left (HL ξ v) w0
    have hb := mul_le_mul_of_nonneg_left h3 hL.le
    have hc : w*‖v‖≤B := HB ξ θ
    rw [pow_succ]
    change w*(1+‖ξ‖)*‖v‖≤_
    linarith only [ha,hb,hc]

end Input1RegularityFourier
