import DomainSignatures722
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false
noncomputable section
namespace KWModelFieldDeriv722
open KWKerRealSourceBindCore717 KWKerRealDomain722
open scoped ContDiff

theorem modelQ_pos (q : Space) (hq : 0 < q 2) : 0 < modelQ q := by
  exact KWKerRealRadialClose719.modelQ_pos_source hq

theorem denom_ne_zero (q : Space) (hq : 0 < q 2) : denom q ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) hq.ne') (modelQ_pos q hq).ne'

theorem coord_deriv (q : Space) (i : Fin 3) :
    HasFDerivAt (fun z : Space => z i) (EuclideanSpace.proj i : Space →L[ℝ] ℝ) q :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt

theorem square_deriv (q : Space) (i : Fin 3) :
    HasFDerivAt (fun z : Space => z i ^ 2)
      ((2 * q i) • (EuclideanSpace.proj i : Space →L[ℝ] ℝ)) q := by
  convert (coord_deriv q i).mul (coord_deriv q i) using 1 <;>
    simp only [pow_two, two_mul, add_smul]

theorem modelQ_hasFDerivAt (q : Space) : HasFDerivAt modelQ (dq q) q := by
  convert ((square_deriv q 0).add (square_deriv q 1)).add
    ((square_deriv q 2).const_mul (4/3 : ℝ)) using 1 <;>
    ext v <;> simp [dq, modelQ] <;> ring

theorem denom_hasFDerivAt (q : Space) : HasFDerivAt denom (ddenom q) q := by
  convert ((coord_deriv q 2).const_mul 2).mul (modelQ_hasFDerivAt q) using 1 <;>
    ext v <;> simp [ddenom, denom] <;> ring

theorem numerator_hasFDerivAt (q : Space) (i : Fin 3) :
    HasFDerivAt (fun z => numerator z i) (dnumerator q i) q := by
  fin_cases i
  · exact (square_deriv q 0).sub (square_deriv q 1)
  · convert ((coord_deriv q 0).const_mul 2).mul (coord_deriv q 1) using 1
    ext v
    simp [dnumerator]
    <;> ring
  · convert ((square_deriv q 0).add (square_deriv q 1)).add
      ((square_deriv q 2).const_mul 4) using 1
    ext v
    simp [dnumerator]
    <;> ring

theorem quotient_deriv {a b : Space → ℝ} {a' b' : Space →L[ℝ] ℝ}
    {q : Space} (ha : HasFDerivAt a a' q) (hb : HasFDerivAt b b' q)
    (hne : b q ≠ 0) :
    HasFDerivAt (fun z => a z / b z)
      ((b q)⁻¹ • a' - (a q / b q ^ 2) • b') q := by
  convert ha.mul ((hasDerivAt_inv hne).comp_hasFDerivAt q hb) using 1 <;>
    ext v <;> simp [div_eq_mul_inv] <;> field_simp <;> ring

theorem ratio_hasFDerivAt (q : Space) (hq : 0 < q 2) (i : Fin 3) :
    HasFDerivAt (fun z => numerator z i / denom z) (dratio q i) q := by
  exact quotient_deriv (numerator_hasFDerivAt q i) (denom_hasFDerivAt q)
    (denom_ne_zero q hq)

theorem modelHiggs_hasFDerivAt (q : Space) (hq : 0 < q 2) (i : Fin 3) :
    HasFDerivAt (fun z => modelHiggs z i) (dModelHiggs q i) q := by
  fin_cases i
  · convert ((ratio_hasFDerivAt q hq 0).neg.smul_const (sigma 0)).sub
      ((ratio_hasFDerivAt q hq 1).smul_const (sigma 1)) using 1
    ext v j
    simp [dModelHiggs]
  · exact ((ratio_hasFDerivAt q hq 1).smul_const (sigma 0)).sub
      ((ratio_hasFDerivAt q hq 0).smul_const (sigma 1))
  · convert (ratio_hasFDerivAt q hq 2).neg.smul_const (sigma 2) using 1
    ext v j
    simp [dModelHiggs]

theorem modelConnection_hasFDerivAt (q : Space) (hq : 0 < q 2) (i : Fin 3) :
    HasFDerivAt (fun z => modelConnection z i) (dModelConnection q i) q := by
  have hQ := (modelQ_pos q hq).ne'
  fin_cases i
  · convert (quotient_deriv (coord_deriv q 1).neg (modelQ_hasFDerivAt q) hQ).smul_const
      (sigma 2) using 1 <;> ext v j <;> simp [dModelConnection] <;>
      field_simp <;> ring <;> simp
  · convert (quotient_deriv (coord_deriv q 0) (modelQ_hasFDerivAt q) hQ).smul_const
      (sigma 2) using 1 <;> ext v j <;> simp [dModelConnection] <;>
      field_simp <;> ring <;> simp
  · exact hasFDerivAt_const ((0 : ℝ) • sigma 2) q

theorem modelHiggsDerivativeSupplier : ModelHiggsDerivativeSupplier :=
  modelHiggs_hasFDerivAt

theorem modelConnectionDerivativeSupplier : ModelConnectionDerivativeSupplier :=
  modelConnection_hasFDerivAt

theorem modelHiggs_partial (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    modelPartial (fun z => modelHiggs z j) q i = dModelHiggs q j (sigma i) := by
  unfold modelPartial
  rw [(modelHiggs_hasFDerivAt q hq j).fderiv]

theorem modelConnection_partial (q : Space) (hq : 0 < q 2) (i j : Fin 3) :
    modelPartial (fun z => modelConnection z j) q i =
      dModelConnection q j (sigma i) := by
  unfold modelPartial
  rw [(modelConnection_hasFDerivAt q hq j).fderiv]

theorem modelHiggs_contDiffAt (q : Space) (hq : 0 < q 2) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => modelHiggs z i) q := by
  exact KWKerRealRadialClose719.higgs_smooth_at hq i

theorem modelConnection_contDiffAt (q : Space) (hq : 0 < q 2) (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => modelConnection z i) q := by
  exact KWKerRealRadialClose719.connection_smooth_at hq i

end KWModelFieldDeriv722
