import KerRealCovariantSquareCompletion882
import KerRealHiggsMassPairing884
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWTargetApproximation KWStaticKWAlgebra
open KerRealCovariantSquareCompletion882 KerRealNestedOperatorCompletion880
open scoped ContDiff RealInnerProductSpace ENNReal
namespace KerRealLocalGreenCurrent888

/-- Skewness of the literal, unscaled colour bracket in its Euclidean pairing. -/
theorem bracket_skew (A v w : Vec) :
    (∑ k : Fin 3, bracket A w k * v k) +
      (∑ k : Fin 3, w k * bracket A v k) = 0 := by
  simp [Fin.sum_univ_succ, bracket]
  ring

theorem packed_bracket_skew (A : Vec) (v w : FieldValue) :
    (∑ c, bracket A (fun k => w (c.1,(c.2.1,k))) c.2.2 * v c) +
      (∑ c, w c * bracket A (fun k => v (c.1,(c.2.1,k))) c.2.2) = 0 := by
  rw [← Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro t ht
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.sum_add_distrib]
  exact bracket_skew A (fun k => v (t,(i,k))) (fun k => w (t,(i,k)))

theorem inner_coordinate_rule (g h : Field) (z : SpatialPoint) (j : Fin 3)
    (hg : ∀ c, DifferentiableAt ℝ (fun q => g q c) z)
    (hh : ∀ c, DifferentiableAt ℝ (fun q => h q c) z) :
    spatialCoordDeriv (fun q => inner (g q) (h q)) z j =
      ∑ c, (spatialCoordDeriv (fun q => h q c) z j * g z c +
        h z c * spatialCoordDeriv (fun q => g q c) z j) := by
  have H := HasDerivAt.sum (u := Finset.univ) (fun c _ =>
    (KerRealPotentialLeibniz874.coordinate_hasDerivAt _ j z (hh c)).mul
      (KerRealPotentialLeibniz874.coordinate_hasDerivAt _ j z (hg c)))
  simp only [PiLp.inner_apply]
  change deriv (fun s => ∑ c, h (Function.update z j s) c *
    g (Function.update z j s) c) (z j) = _
  simpa only [Function.update_eq_self] using H.deriv

/-- The only analytic hypotheses here are ordinary first derivatives at one point. -/
theorem covariant_inner_rule (d : Data) (g h : Field) (z : SpatialPoint) (j : Fin 3)
    (hg : ∀ c, DifferentiableAt ℝ (fun q => g q c) z)
    (hh : ∀ c, DifferentiableAt ℝ (fun q => h q c) z) :
    spatialCoordDeriv (fun q => inner (g q) (h q)) z j =
      inner (covD d j g z) (h z) + inner (g z) (covD d j h z) := by
  rw [inner_coordinate_rule g h z j hg hh]
  simp only [PiLp.inner_apply]
  change (∑ c, (spatialCoordDeriv (fun q => h q c) z j * g z c +
    h z c * spatialCoordDeriv (fun q => g q c) z j)) =
    (∑ c, h z c * (spatialCoordDeriv (fun q => g q c) z j +
      bracket ((staticBackground d).1 (insertTime 0 z) j.succ)
        (fun k => g z (c.1,(c.2.1,k))) c.2.2)) +
    (∑ c, (spatialCoordDeriv (fun q => h q c) z j +
      bracket ((staticBackground d).1 (insertTime 0 z) j.succ)
        (fun k => h z (c.1,(c.2.1,k))) c.2.2) * g z c)
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  have H := packed_bracket_skew ((staticBackground d).1 (insertTime 0 z) j.succ)
    (g z) (h z)
  linarith

theorem proj0_smooth (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (proj 0 f) spatialH := by
  apply (contDiffOn_piLp (2 : ENNReal)).mpr
  rintro ⟨t,i,k⟩
  change ContDiffOn ℝ _ (fun q => projValue 0 (f q) (t,(i,k))) spatialH
  simp only [KerRealTypeIPreparation858.proj0_apply]
  split_ifs
  · exact (contDiffOn_piLp (2 : ENNReal)).mp hf _
  · exact contDiffOn_const

theorem covD_component_smooth (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (g : Field) (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (j : Fin 3) (c : Fin 2 × (Fin 4 × Fin 3)) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q => covD d j g q c) spatialH := by
  have hv := (contDiffOn_piLp (2 : ENNReal)).mp hg
  have hA (k : Fin 3) :=
    KerRealA1SmoothPotential846.backgroundA_smooth d hs.1 j.succ k
  have hb : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun q => bracket ((staticBackground d).1 (insertTime 0 q) j.succ)
        (fun k => g q (c.1,(c.2.1,k))) c.2.2) spatialH := by
    rcases c with ⟨t,i,k⟩
    fin_cases k
    · exact ((hA 1).mul (hv (t,(i,2)))).sub ((hA 2).mul (hv (t,(i,1))))
    · exact ((hA 2).mul (hv (t,(i,0)))).sub ((hA 0).mul (hv (t,(i,2))))
    · exact ((hA 0).mul (hv (t,(i,1)))).sub ((hA 1).mul (hv (t,(i,0))))
  exact (coordinate_smooth _ (hv c) j).add hb

end KerRealLocalGreenCurrent888
