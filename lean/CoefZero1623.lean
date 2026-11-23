import KerRealPompeiuDisk789

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealOddSixCoefZero228
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open scoped Topology

theorem pairDerivative_zero_on_halfspace (m : SpatialPoint → PairValue)
    (hm0 : ∀ z ∈ spatialH, m z = 0) (z : SpatialPoint) (hz : z ∈ spatialH)
    (j : Fin 3) : pairDerivative m j z = 0 := by
  have ho : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)
  have hc : Continuous (fun s : ℝ => Function.update z j s) :=
    continuous_const.update j continuous_id
  have ht : Filter.Tendsto (fun s : ℝ => Function.update z j s)
      (𝓝 (z j)) (𝓝 z) := by
    simpa using hc.continuousAt.tendsto (x := z j)
  have he : ∀ᶠ s in 𝓝 (z j), Function.update z j s ∈ spatialH :=
    ht.eventually (ho.mem_nhds hz)
  ext k
  change deriv (fun s => m (Function.update z j s) k) (z j) = 0
  have heq : (fun s => m (Function.update z j s) k) =ᶠ[𝓝 (z j)]
      (fun _ => (0 : ℝ)) := he.mono (fun s hs => by simp [hm0 _ hs])
  exact heq.deriv_eq.trans (deriv_const _ _)

theorem conjugateProduct_zero (d : Data) (z : SpatialPoint) :
    conjugateProduct d 0 z = 0 := by
  ext k
  fin_cases k <;> simp [conjugateProduct]

theorem kc_coefficients_zero228 (d : Data) (weight : SpatialPoint → ℝ)
    (hwpos : ∀ z ∈ spatialH, 0 < weight z)
    (b c K m : SpatialPoint → PairValue)
    (hm0 : ∀ z ∈ spatialH, m z = 0)
    (hmu : ∀ z ∈ spatialH, MuRelations weight c K m z)
    (hbm : ∀ z ∈ spatialH, b z = Real.sqrt 2 • conjugateProduct d (m z) z) :
    ∀ z ∈ spatialH, b z = 0 ∧ c z = 0 ∧ K z = 0 := by
  intro z hz
  have hd := pairDerivative_zero_on_halfspace m hm0 z hz
  have hw : (weight z)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hwpos z hz))
  have hb : b z = 0 := by rw [hbm z hz, hm0 z hz, conjugateProduct_zero, smul_zero]
  rcases hmu z hz with ⟨hK, hc0, hc1⟩
  have hK0 : K z = 0 := by
    rw [hd 2] at hK
    exact (smul_eq_zero.mp hK.symm).resolve_left hw
  have hc : c z = 0 := by
    rw [hd 1, hd 0] at hc0 hc1
    simp only [PiLp.zero_apply, sub_self, add_zero] at hc0 hc1
    ext k
    fin_cases k
    · exact (mul_eq_zero.mp hc0.symm).resolve_left hw
    · exact (mul_eq_zero.mp hc1.symm).resolve_left hw
  exact ⟨hb, hc, hK0⟩

end KerRealOddSixCoefZero228
