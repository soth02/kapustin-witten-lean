/-
Packet 078 lane A: the ACTUAL Fréchet derivative of the frozen cone map
`KWHemisphere078.cone078` and its determinant in the standard basis.

Nothing here is a matrix formula standing in for a derivative: `coneDeriv078 q`
is an explicit `ContinuousLinearMap`, `hasFDerivAt_cone078` is `HasFDerivAt` of
the literal frozen `cone078`, and `det_coneDeriv078` is the determinant of that
same continuous linear map, computed through `LinearMap.det_toMatrix` in the
standard orthonormal basis of `E3`.
-/
import MeasureInterface078

set_option autoImplicit false

noncomputable section

namespace KWLaneA078

open KWPhysPolar KWRot076 KWDeriv075 KWHemisphere078

/-! ## 0. Standard basis vectors and coordinate projections of `E3` -/

/-- The `i`-th standard basis vector of `E3`. -/
noncomputable def e078 (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

@[simp] theorem e078_apply (i j : Fin 3) : e078 i j = if j = i then (1:ℝ) else 0 := by
  simp [e078, EuclideanSpace.single_apply]

@[simp] theorem e078_0_0 : e078 0 0 = (1:ℝ) := by rw [e078_apply, if_pos rfl]
@[simp] theorem e078_0_1 : e078 0 1 = (0:ℝ) := by
  rw [e078_apply, if_neg (by decide : ¬((1:Fin 3) = 0))]
@[simp] theorem e078_0_2 : e078 0 2 = (0:ℝ) := by
  rw [e078_apply, if_neg (by decide : ¬((2:Fin 3) = 0))]
@[simp] theorem e078_1_0 : e078 1 0 = (0:ℝ) := by
  rw [e078_apply, if_neg (by decide : ¬((0:Fin 3) = 1))]
@[simp] theorem e078_1_1 : e078 1 1 = (1:ℝ) := by rw [e078_apply, if_pos rfl]
@[simp] theorem e078_1_2 : e078 1 2 = (0:ℝ) := by
  rw [e078_apply, if_neg (by decide : ¬((2:Fin 3) = 1))]
@[simp] theorem e078_2_0 : e078 2 0 = (0:ℝ) := by
  rw [e078_apply, if_neg (by decide : ¬((0:Fin 3) = 2))]
@[simp] theorem e078_2_1 : e078 2 1 = (0:ℝ) := by
  rw [e078_apply, if_neg (by decide : ¬((1:Fin 3) = 2))]
@[simp] theorem e078_2_2 : e078 2 2 = (1:ℝ) := by rw [e078_apply, if_pos rfl]

/-- The `i`-th coordinate functional of `E3`, as a continuous linear map. -/
noncomputable def P078 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem P078_apply (i : Fin 3) (x : E3) : P078 i x = x i := rfl

theorem hasFDerivAt_P078 (i : Fin 3) (q : E3) :
    HasFDerivAt (fun x : E3 => x i) (P078 i) q := (P078 i).hasFDerivAt

/-- Componentwise extensionality for `E3`. -/
theorem e3_ext {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## 1. The three rows of the Jacobian, as continuous linear functionals -/

/-- Row of `∂(t s cos φ)`. -/
noncomputable def rowX078 (q : E3) : E3 →L[ℝ] ℝ :=
  (Real.cos (q 2) * s075 (q 1)) • P078 0
    + (-(q 0) * q 1 / s075 (q 1) * Real.cos (q 2)) • P078 1
    + (-(q 0) * s075 (q 1) * Real.sin (q 2)) • P078 2

/-- Row of `∂(t s sin φ)`. -/
noncomputable def rowY078 (q : E3) : E3 →L[ℝ] ℝ :=
  (Real.sin (q 2) * s075 (q 1)) • P078 0
    + (-(q 0) * q 1 / s075 (q 1) * Real.sin (q 2)) • P078 1
    + (q 0 * s075 (q 1) * Real.cos (q 2)) • P078 2

/-- Row of `∂(t h)`. -/
noncomputable def rowZ078 (q : E3) : E3 →L[ℝ] ℝ :=
  (q 1) • P078 0 + (q 0) • P078 1

@[simp] theorem rowX078_apply (q x : E3) :
    rowX078 q x = (Real.cos (q 2) * s075 (q 1)) * x 0
      + (-(q 0) * q 1 / s075 (q 1) * Real.cos (q 2)) * x 1
      + (-(q 0) * s075 (q 1) * Real.sin (q 2)) * x 2 := by
  simp [rowX078]

@[simp] theorem rowY078_apply (q x : E3) :
    rowY078 q x = (Real.sin (q 2) * s075 (q 1)) * x 0
      + (-(q 0) * q 1 / s075 (q 1) * Real.sin (q 2)) * x 1
      + (q 0 * s075 (q 1) * Real.cos (q 2)) * x 2 := by
  simp [rowY078]

@[simp] theorem rowZ078_apply (q x : E3) :
    rowZ078 q x = (q 1) * x 0 + (q 0) * x 1 := by
  simp [rowZ078]

/-! ## 2. The derivative continuous linear map -/

/-- **The Jacobian of the frozen cone map**, as an explicit continuous linear map. -/
noncomputable def coneDeriv078 (q : E3) : E3 →L[ℝ] E3 :=
  (rowX078 q).smulRight (e078 0)
    + (rowY078 q).smulRight (e078 1)
    + (rowZ078 q).smulRight (e078 2)

@[simp] theorem coneDeriv078_apply_zero (q x : E3) : coneDeriv078 q x 0 = rowX078 q x := by
  show (rowX078 q x • e078 0 + rowY078 q x • e078 1 + rowZ078 q x • e078 2) 0 = _
  simp [PiLp.add_apply, PiLp.smul_apply]

@[simp] theorem coneDeriv078_apply_one (q x : E3) : coneDeriv078 q x 1 = rowY078 q x := by
  show (rowX078 q x • e078 0 + rowY078 q x • e078 1 + rowZ078 q x • e078 2) 1 = _
  simp [PiLp.add_apply, PiLp.smul_apply]

@[simp] theorem coneDeriv078_apply_two (q x : E3) : coneDeriv078 q x 2 = rowZ078 q x := by
  show (rowX078 q x • e078 0 + rowY078 q x • e078 1 + rowZ078 q x • e078 2) 2 = _
  simp [PiLp.add_apply, PiLp.smul_apply]

/-! ## 3. The cone map as a sum of scalar multiples of basis vectors -/

theorem cone078_eq_sum (q : E3) :
    cone078 q = (q 0 * (Real.cos (q 2) * s075 (q 1))) • e078 0
      + (q 0 * (Real.sin (q 2) * s075 (q 1))) • e078 1
      + (q 0 * q 1) • e078 2 := by
  refine e3_ext ?_ ?_ ?_
  · rw [cone078_zero]
    show _ = (_ • e078 0 + _ • e078 1 + _ • e078 2) 0
    simp [PiLp.add_apply, PiLp.smul_apply]
  · rw [cone078_one]
    show _ = (_ • e078 0 + _ • e078 1 + _ • e078 2) 1
    simp [PiLp.add_apply, PiLp.smul_apply]
  · rw [cone078_two]
    show _ = (_ • e078 0 + _ • e078 1 + _ • e078 2) 2
    simp [PiLp.add_apply, PiLp.smul_apply]

/-! ## 4. The derivative of `h ↦ s075 h` read on `E3` -/

theorem hasFDerivAt_s078 {q : E3} (hq : q ∈ C078) :
    HasFDerivAt (fun x : E3 => s075 (x 1)) ((-(q 1) / s075 (q 1)) • P078 1) q := by
  obtain ⟨_, _, hh0, hh1, _, _⟩ := hq
  have hs : (0:ℝ) < s075 (q 1) := s075_pos hh0 hh1
  have hs0 : s075 (q 1) ≠ 0 := ne_of_gt hs
  have hsq : (s075 (q 1)) ^ 2 = 1 - (q 1) ^ 2 := s075_sq hh1 hh0
  have hne : (1 : ℝ) - (q 1) ^ 2 ≠ 0 := by
    rw [← hsq]; positivity
  have hbase : HasFDerivAt (fun x : E3 => 1 - (x 1) ^ 2)
      ((-(2 * q 1)) • P078 1) q := by
    have h1 : HasFDerivAt (fun x : E3 => x 1) (P078 1) q := hasFDerivAt_P078 1 q
    have h2 := ((hasFDerivAt_const (1:ℝ) q).sub (h1.mul h1))
    have hfe : (fun x : E3 => 1 - x 1 * x 1) = fun x : E3 => 1 - (x 1) ^ 2 := by
      funext x; ring
    rw [hfe] at h2
    refine h2.congr_fderiv ?_
    ext x
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, P078_apply,
      smul_eq_mul]
    ring
  have key := hbase.sqrt (by simpa using hne)
  refine key.congr_fderiv ?_
  rw [smul_smul]
  have hsr : Real.sqrt (1 - (q 1) ^ 2) = s075 (q 1) := rfl
  rw [hsr]
  congr 1
  field_simp
  ring

/-! ## 5. The three coordinate derivatives -/

theorem hasFDerivAt_gX {q : E3} (hq : q ∈ C078) :
    HasFDerivAt (fun x : E3 => x 0 * (Real.cos (x 2) * s075 (x 1))) (rowX078 q) q := by
  obtain ⟨_, _, hh0, hh1, _, _⟩ := (mem_C078_iff q).mp hq
  have hs : (0:ℝ) < s075 (q 1) := s075_pos hh0 hh1
  have hs0 : s075 (q 1) ≠ 0 := ne_of_gt hs
  have hsd := hasFDerivAt_s078 hq
  have hc : HasFDerivAt (fun x : E3 => Real.cos (x 2)) ((-Real.sin (q 2)) • P078 2) q :=
    (hasFDerivAt_P078 2 q).cos
  have hprod := hc.mul hsd
  have htot := (hasFDerivAt_P078 0 q).mul hprod
  refine htot.congr_fderiv ?_
  ext x
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, P078_apply,
    smul_eq_mul, rowX078_apply]
  field_simp
  ring

theorem hasFDerivAt_gY {q : E3} (hq : q ∈ C078) :
    HasFDerivAt (fun x : E3 => x 0 * (Real.sin (x 2) * s075 (x 1))) (rowY078 q) q := by
  obtain ⟨_, _, hh0, hh1, _, _⟩ := (mem_C078_iff q).mp hq
  have hs : (0:ℝ) < s075 (q 1) := s075_pos hh0 hh1
  have hs0 : s075 (q 1) ≠ 0 := ne_of_gt hs
  have hsd := hasFDerivAt_s078 hq
  have hc : HasFDerivAt (fun x : E3 => Real.sin (x 2)) ((Real.cos (q 2)) • P078 2) q :=
    (hasFDerivAt_P078 2 q).sin
  have hprod := hc.mul hsd
  have htot := (hasFDerivAt_P078 0 q).mul hprod
  refine htot.congr_fderiv ?_
  ext x
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, P078_apply,
    smul_eq_mul, rowY078_apply]
  field_simp
  ring

theorem hasFDerivAt_gZ (q : E3) :
    HasFDerivAt (fun x : E3 => x 0 * x 1) (rowZ078 q) q := by
  have htot := (hasFDerivAt_P078 0 q).mul (hasFDerivAt_P078 1 q)
  refine htot.congr_fderiv ?_
  ext x
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, P078_apply,
    smul_eq_mul, rowZ078_apply]
  ring

/-! ## 6. The Fréchet derivative of the frozen cone map -/

theorem hasFDerivAt_cone078 {q : E3} (hq : q ∈ C078) :
    HasFDerivAt cone078 (coneDeriv078 q) q := by
  have hfun : cone078 = fun x : E3 =>
      (x 0 * (Real.cos (x 2) * s075 (x 1))) • e078 0
        + (x 0 * (Real.sin (x 2) * s075 (x 1))) • e078 1
        + (x 0 * x 1) • e078 2 := funext cone078_eq_sum
  rw [hfun]
  exact (((hasFDerivAt_gX hq).smul_const (e078 0)).add
    ((hasFDerivAt_gY hq).smul_const (e078 1))).add ((hasFDerivAt_gZ q).smul_const (e078 2))

/-! ## 7. The determinant in the standard basis -/

theorem toMatrix_coneDeriv078 (q : E3) (i j : Fin 3) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      ((coneDeriv078 q : E3 →ₗ[ℝ] E3)) i j = coneDeriv078 q (e078 j) i := by
  rw [LinearMap.toMatrix_apply]
  rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [OrthonormalBasis.coe_toBasis]
  simp [e078, EuclideanSpace.basisFun_apply]

theorem det_coneDeriv078 {q : E3} (hq : q ∈ C078) :
    (coneDeriv078 q).det = -(q 0) ^ 2 := by
  obtain ⟨_, _, hh0, hh1, _, _⟩ := hq
  have hs : (0:ℝ) < s075 (q 1) := s075_pos hh0 hh1
  have hs0 : s075 (q 1) ≠ 0 := ne_of_gt hs
  have hsq : (s075 (q 1)) ^ 2 = 1 - (q 1) ^ 2 := s075_sq hh1 hh0
  have hpy : Real.sin (q 2) ^ 2 + Real.cos (q 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (q 2)
  have hfact : (coneDeriv078 q).det
      = -(q 0) ^ 2 * ((Real.sin (q 2) ^ 2 + Real.cos (q 2) ^ 2)
          * ((s075 (q 1)) ^ 2 + (q 1) ^ 2)) := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp only [toMatrix_coneDeriv078, coneDeriv078_apply_zero, coneDeriv078_apply_one,
      coneDeriv078_apply_two, rowX078_apply, rowY078_apply, rowZ078_apply,
      e078_0_0, e078_0_1, e078_0_2, e078_1_0, e078_1_1, e078_1_2,
      e078_2_0, e078_2_1, e078_2_2]
    field_simp
    linear_combination
      (-(s075 (q 1) * q 0 ^ 2 * (q 1 ^ 2 + s075 (q 1) ^ 2))) * hpy
  rw [hfact, hpy, hsq]
  ring

theorem abs_det_coneDeriv078 {q : E3} (hq : q ∈ C078) :
    |(coneDeriv078 q).det| = (q 0) ^ 2 := by
  rw [det_coneDeriv078 hq, abs_neg, abs_of_nonneg (sq_nonneg (q 0))]

/-! ## 8. Non-vacuity: the hypothesis `q ∈ C078` is satisfiable, with nonzero determinant -/

/-- An explicit interior point of the cone parameter box. -/
noncomputable def qwit078 : E3 := (1/2 : ℝ) • e078 0 + (1/2 : ℝ) • e078 1

@[simp] theorem qwit078_zero : qwit078 0 = (1/2 : ℝ) := by
  simp [qwit078, PiLp.add_apply, PiLp.smul_apply]

@[simp] theorem qwit078_one : qwit078 1 = (1/2 : ℝ) := by
  simp [qwit078, PiLp.add_apply, PiLp.smul_apply]

@[simp] theorem qwit078_two : qwit078 2 = (0 : ℝ) := by
  simp [qwit078, PiLp.add_apply, PiLp.smul_apply]

theorem qwit078_mem : qwit078 ∈ C078 := by
  refine (mem_C078_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qwit078_zero]; norm_num
  · rw [qwit078_zero]; norm_num
  · rw [qwit078_one]; norm_num
  · rw [qwit078_one]; norm_num
  · rw [qwit078_two]; exact neg_lt_zero.mpr Real.pi_pos
  · rw [qwit078_two]; exact Real.pi_pos

theorem nonempty_C078 : C078.Nonempty := ⟨qwit078, qwit078_mem⟩

/-- The Jacobian determinant is genuinely nonzero on the box. -/
theorem det_coneDeriv078_witness : (coneDeriv078 qwit078).det = -(1/4 : ℝ) := by
  rw [det_coneDeriv078 qwit078_mem, qwit078_zero]; norm_num

theorem det_coneDeriv078_ne_zero : (coneDeriv078 qwit078).det ≠ 0 := by
  rw [det_coneDeriv078_witness]; norm_num

end KWLaneA078
