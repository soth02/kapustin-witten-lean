import ActualContinuousRepresentative

/-! Quantitative regularity of the literal normalized 24-component potential.
The only source input is its existing L8 bound. Compact support supplies L1;
no pointwise regularity of the original weak field or its source is assumed. -/
noncomputable section
set_option autoImplicit false
namespace KWActualPotentialHolder
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2QuadraticAlgebra
open KWA3EuclideanCoordinates KWWeakClifford KWLocalizedWeakSource
open KWActualPotentialData KWActualPotentialIdentification KWKernelL8Potential
open KWDiracKernel MeasureTheory Set Filter
open scoped Topology

def sourceComponent (chi : Point → ℝ) (B v : Correction) (a : Fin 8) (k : Fin 3) :
    Point → ℝ := fun y => localizedSource chi B v y (a,k)

def rowBound (chi : Point → ℝ) (B v : Correction) (k : Fin 3) : ℝ :=
  ∑ a : Fin 8, (KWKernelL8Near.nearConstant *
    (eLpNorm (sourceComponent chi B v a k) 8 volume).toReal +
      4 * ∫ y, |sourceComponent chi B v a k y|)

def rowHolder (chi : Point → ℝ) (B v : Correction) (k : Fin 3) : ℝ :=
  ∑ a : Fin 8, KWKernelL8Holder.holderConstant *
    (eLpNorm (sourceComponent chi B v a k) 8 volume).toReal

def boundConstant (chi : Point → ℝ) (B v : Correction) : ℝ :=
  (∑ k : Fin 3, rowBound chi B v k) / kernelMass

def holderConstant (chi : Point → ℝ) (B v : Correction) : ℝ :=
  (∑ k : Fin 3, rowHolder chi B v k) / kernelMass

theorem source_component_integrable (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume)
    (a : Fin 8) (k : Fin 3) : Integrable (sourceComponent chi B v a k) := by
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℝ) (a,k)).integrable_comp
    (compact_memLp_eight_integrable _ hs (localizedSource_compact chi hchi B v))

theorem row_bound_nonneg (chi : Point → ℝ) (B v : Correction) (k : Fin 3) :
    0 ≤ rowBound chi B v k := by
  apply Finset.sum_nonneg
  intro a _
  exact add_nonneg (mul_nonneg KWKernelL8Near.near_constant_nonneg ENNReal.toReal_nonneg)
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => abs_nonneg _)))

theorem row_holder_nonneg (chi : Point → ℝ) (B v : Correction) (k : Fin 3) :
    0 ≤ rowHolder chi B v k := by
  exact Finset.sum_nonneg (fun _ _ =>
    mul_nonneg KWKernelL8Holder.holder_constant_nonneg ENNReal.toReal_nonneg)

theorem bound_constant_nonneg (chi : Point → ℝ) (B v : Correction) :
    0 ≤ boundConstant chi B v :=
  div_nonneg (Finset.sum_nonneg (fun k _ => row_bound_nonneg chi B v k))
    kernel_mass_positive.le

theorem holder_constant_nonneg (chi : Point → ℝ) (B v : Correction) :
    0 ≤ holderConstant chi B v :=
  div_nonneg (Finset.sum_nonneg (fun k _ => row_holder_nonneg chi B v k))
    kernel_mass_positive.le

theorem rowPotential_bound (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume)
    (epsilon : ℝ) (r : Fin 8) (k : Fin 3) (x : Point) :
    |rowPotential chi B v epsilon r k x| ≤ rowBound chi B v k := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  exact potential_bound epsilon r a _ (localized_source_component_memLp chi B v hs a k)
    (source_component_integrable chi hchi B v hs a k) x

theorem rowPotential_difference (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume)
    (epsilon : ℝ) (r : Fin 8) (k : Fin 3) (x y : Point) :
    |rowPotential chi B v epsilon r k x - rowPotential chi B v epsilon r k y| ≤
      rowHolder chi B v k * ‖x-y‖^(1/2 : ℝ) := by
  unfold rowPotential
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : Fin 8, |potential epsilon r a (sourceComponent chi B v a k) x -
        potential epsilon r a (sourceComponent chi B v a k) y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 8, KWKernelL8Holder.holderConstant *
        (eLpNorm (sourceComponent chi B v a k) 8 volume).toReal * ‖x-y‖^(1/2 : ℝ) := by
      exact Finset.sum_le_sum (fun a _ =>
        KWKernelL8Holder.potential_difference_bound epsilon r a _
          (localized_source_component_memLp chi B v hs a k)
          (source_component_integrable chi hchi B v hs a k) x y)
    _ = _ := by rw [← Finset.sum_mul]; rfl

theorem state_norm_le_of_components (w : State) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i k, |w.1 i k| ≤ C) (hp : ∀ i k, |w.2 i k| ≤ C) : ‖w‖ ≤ C := by
  rw [Prod.norm_def]
  apply max_le
  · exact (pi_norm_le_iff_of_nonneg hC).mpr (fun i =>
      (pi_norm_le_iff_of_nonneg hC).mpr (fun k => by simpa only [Real.norm_eq_abs] using ha i k))
  · exact (pi_norm_le_iff_of_nonneg hC).mpr (fun i =>
      (pi_norm_le_iff_of_nonneg hC).mpr (fun k => by simpa only [Real.norm_eq_abs] using hp i k))

theorem normalized_row_bound (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume)
    (r : Fin 8) (k : Fin 3) (x : Point) :
    |rowPotential chi B v 0 r k x / kernelMass| ≤ boundConstant chi B v := by
  rw [abs_div, abs_of_pos kernel_mass_positive]
  apply div_le_div_of_nonneg_right _ kernel_mass_positive.le
  exact (rowPotential_bound chi hchi B v hs 0 r k x).trans
    (Finset.single_le_sum (fun j _ => row_bound_nonneg chi B v j) (Finset.mem_univ k))

theorem normalized_row_difference (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume)
    (r : Fin 8) (k : Fin 3) (x y : Point) :
    |rowPotential chi B v 0 r k x / kernelMass - rowPotential chi B v 0 r k y / kernelMass| ≤
      holderConstant chi B v * ‖x-y‖^(1/2 : ℝ) := by
  rw [← sub_div, abs_div, abs_of_pos kernel_mass_positive]
  have hr := rowPotential_difference chi hchi B v hs 0 r k x y
  have hs : rowHolder chi B v k ≤ ∑ j : Fin 3, rowHolder chi B v j :=
    Finset.single_le_sum (fun j _ => row_holder_nonneg chi B v j) (Finset.mem_univ k)
  calc
    _ ≤ ((∑ j : Fin 3, rowHolder chi B v j) * ‖x-y‖^(1/2 : ℝ)) / kernelMass :=
      div_le_div_of_nonneg_right (hr.trans (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (norm_nonneg _) _)))
        kernel_mass_positive.le
    _ = _ := by unfold holderConstant; ring

theorem potentialRepresentative_bound (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume) (x : Point) :
    ‖correctionValue (potentialRepresentative chi B v) x‖ ≤ boundConstant chi B v := by
  apply state_norm_le_of_components _ _ (bound_constant_nonneg chi B v)
  · intro i k; exact normalized_row_bound chi hchi B v hs (Fin.castAdd 4 i) k x
  · intro i k; exact normalized_row_bound chi hchi B v hs (Fin.natAdd 4 i) k x

theorem potentialRepresentative_difference (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume) (x y : Point) :
    ‖correctionValue (potentialRepresentative chi B v) x -
      correctionValue (potentialRepresentative chi B v) y‖ ≤
        holderConstant chi B v * ‖x-y‖^(1/2 : ℝ) := by
  apply state_norm_le_of_components _ _
    (mul_nonneg (holder_constant_nonneg chi B v) (Real.rpow_nonneg (norm_nonneg _) _))
  · intro i k; exact normalized_row_difference chi hchi B v hs (Fin.castAdd 4 i) k x y
  · intro i k; exact normalized_row_difference chi hchi B v hs (Fin.natAdd 4 i) k x y

theorem potentialRepresentative_bounded_holder (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧
      (∀ x, ‖correctionValue (potentialRepresentative chi B v) x‖ ≤ A) ∧
      (∀ x y, ‖correctionValue (potentialRepresentative chi B v) x -
        correctionValue (potentialRepresentative chi B v) y‖ ≤ M * ‖x-y‖^(1/2 : ℝ)) :=
  ⟨boundConstant chi B v, holderConstant chi B v, bound_constant_nonneg chi B v,
    holder_constant_nonneg chi B v, potentialRepresentative_bound chi hchi B v hs,
    potentialRepresentative_difference chi hchi B v hs⟩

theorem potentialRepresentative_continuous (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume) :
    Continuous (correctionValue (potentialRepresentative chi B v)) := by
  have hc (r : Fin 8) (k : Fin 3) : Continuous (rowPotential chi B v 0 r k) :=
    continuous_finset_sum Finset.univ (fun a _ =>
      KWKernelL8Holder.potential_continuous 0 r a _
        (localized_source_component_memLp chi B v hs a k)
        (source_component_integrable chi hchi B v hs a k))
  apply Continuous.prodMk
  · apply continuous_pi; intro i
    apply continuous_pi; intro k
    exact (hc (Fin.castAdd 4 i) k).div_const kernelMass
  · apply continuous_pi; intro i
    apply continuous_pi; intro k
    exact (hc (Fin.natAdd 4 i) k).div_const kernelMass

theorem potentialRepresentative_fieldVector_bound (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume) (x : Point) :
    ‖fieldVector (potentialRepresentative chi B v) x‖ ≤
      Real.sqrt 24 * boundConstant chi B v := by
  exact (euclideanState_norm_bound _).trans (mul_le_mul_of_nonneg_left
    (potentialRepresentative_bound chi hchi B v hs x) (Real.sqrt_nonneg _))

theorem potentialRepresentative_fieldVector_difference (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hs : MemLp (localizedSource chi B v) 8 volume) (x y : Point) :
    ‖fieldVector (potentialRepresentative chi B v) x -
      fieldVector (potentialRepresentative chi B v) y‖ ≤
        (Real.sqrt 24 * holderConstant chi B v) * ‖x-y‖^(1/2 : ℝ) := by
  change ‖euclideanState _ - euclideanState _‖ ≤ _
  rw [← map_sub]
  exact (euclideanState_norm_bound _).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (potentialRepresentative_difference chi hchi B v hs x y) (Real.sqrt_nonneg _))

end KWActualPotentialHolder
