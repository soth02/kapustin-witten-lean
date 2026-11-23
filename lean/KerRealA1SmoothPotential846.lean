import KerRealStep5RowA1LiteralSystemSmoothValue792
import JointC2Reconstruction
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp

set_option autoImplicit false
noncomputable section
open scoped ContDiff ENNReal
namespace KerRealA1SmoothPotential846
open KWA3StaticSlices KWA3SliceCore KWTargetApproximation KWMinimumTarget
open KWStaticKWAlgebra KWStaticKWReconstruction KWScalarCoordinateBridge
open KWOperatorConjugation KWPrincipalSymbol KWA3OutputL2 KWSequential713

noncomputable def scalarPoint (z : SpatialPoint) : KWCoordinateLaplacian.Point := (z 0,z 1,z 2)

theorem scalarPoint_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) scalarPoint :=
  (contDiff_apply ℝ ℝ 0).prodMk ((contDiff_apply ℝ ℝ 1).prodMk
    (contDiff_apply ℝ ℝ 2))

theorem scalarHalfSpace_open : IsOpen scalarHalfSpace :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_snd)

theorem scalar_smooth (d : Data) (hs : ScalarSmooth d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => U d (insertTime 0 z)) spatialH :=
  hs.comp scalarPoint_smooth.contDiffOn (fun _ hz => hz)

theorem gradient_smooth (d : Data) (hs : ScalarSmooth d) (j : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => gradient (U d) j (insertTime 0 z)) spatialH := by
  have hf := (contDiffOn_infty_iff_fderiv_of_isOpen scalarHalfSpace_open).mp hs
  have hg : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => fderiv ℝ d.scalar (scalarPoint z)) spatialH :=
    hf.2.comp scalarPoint_smooth.contDiffOn (fun _ hz => hz)
  apply (hg.clm_apply (contDiffOn_const (c := KWJointC2Reconstruction.direction j))).congr
  intro z hz
  exact KWJointC2Reconstruction.gradient_eq_fderiv d.scalar (insertTime 0 z) j
    ((hf.1 _ hz).differentiableAt (scalarHalfSpace_open.mem_nhds hz))

theorem polyRe_smooth (d : Data) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => Pr d (insertTime 0 z)) := by
  simp only [Pr, polyRe, roots, KWComplexRootPotential.polynomial, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, KWComplexRootPotential.factor]
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.I_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    Complex.I_im, zero_mul, one_mul, add_zero, zero_add, sub_zero]
  change ContDiff ℝ (∞ : WithTop ℕ∞)
    (fun z : SpatialPoint => (z 0 - d.a) * (z 0 - -d.a) - z 1 * z 1)
  exact (((contDiff_apply ℝ ℝ 0).sub contDiff_const).mul
    ((contDiff_apply ℝ ℝ 0).sub contDiff_const)).sub
      ((contDiff_apply ℝ ℝ 1).mul (contDiff_apply ℝ ℝ 1))

theorem polyIm_smooth (d : Data) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => Pi d (insertTime 0 z)) := by
  simp only [Pi, polyIm, roots, KWComplexRootPotential.polynomial, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, KWComplexRootPotential.factor]
  simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.I_re, Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    Complex.I_im, zero_mul, one_mul, add_zero, zero_add, sub_zero]
  change ContDiff ℝ (∞ : WithTop ℕ∞)
    (fun z : SpatialPoint => (z 0 - d.a) * z 1 + z 1 * (z 0 - -d.a))
  exact (((contDiff_apply ℝ ℝ 0).sub contDiff_const).mul
    (contDiff_apply ℝ ℝ 1)).add
      ((contDiff_apply ℝ ℝ 1).mul ((contDiff_apply ℝ ℝ 0).sub contDiff_const))

theorem backgroundA_smooth (d : Data) (hs : ScalarSmooth d) (i : Fin 4) (k : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => (staticSliceBackground d).1 z i k) spatialH := by
  have hg := gradient_smooth d hs
  fin_cases i <;> fin_cases k <;>
    simp only [staticSliceBackground, restrictCorrection, staticBackground, connection,
      KWStaticKWDerivatives.reconstructedA, staticA, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Pi.zero_apply, Pi.neg_apply] <;>
    first | exact contDiffOn_const | exact hg _ | exact (hg _).neg

theorem backgroundP_smooth (d : Data) (hs : ScalarSmooth d) (i : Fin 4) (k : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => (staticSliceBackground d).2 z i k) spatialH := by
  have hg := gradient_smooth d hs
  have he := (scalar_smooth d hs).neg.exp
  have hr := he.mul (polyRe_smooth d).contDiffOn
  have hi := he.mul (polyIm_smooth d).contDiffOn
  fin_cases i <;> fin_cases k <;>
    simp only [staticSliceBackground, restrictCorrection, staticBackground, higgs,
      KWStaticKWDerivatives.reconstructedPhi, staticPhi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Pi.zero_apply] <;>
    first | exact contDiffOn_const | exact hg _ | exact hr | exact hi |
      simpa only [neg_mul] using hi.neg

theorem bracket_smooth {a b : SpatialPoint → Vec}
    (ha : ∀ k, ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => a z k) spatialH)
    (hb : ∀ k, ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => b z k) spatialH) (k : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => bracket (a z) (b z) k) spatialH := by
  fin_cases k <;> simp only [bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] <;> exact ((ha _).mul (hb _)).sub ((ha _).mul (hb _))

theorem row_polynomial_smooth (a b : Fields) (r : Fin 8) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun AP : Fields × Fields =>
      KWA3StaticTimeSplit.normalize (orderedRows AP.1 AP.2 a b 0 0) r k) := by
  have hA (i : Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun AP : Fields × Fields => AP.1 i) :=
    (contDiff_apply ℝ Vec i).comp contDiff_fst
  have hP (i : Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun AP : Fields × Fields => AP.2 i) :=
    (contDiff_apply ℝ Vec i).comp contDiff_snd
  have hbr {f g : Fields × Fields → Vec}
      (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
      (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun AP => bracket (f AP) (g AP)) := by
    apply contDiff_pi.mpr
    intro c
    have hf' := contDiff_pi.mp hf
    have hg' := contDiff_pi.mp hg
    fin_cases c <;> simp only [bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;> exact ((hf' _).mul (hg' _)).sub ((hf' _).mul (hg' _))
  have hc (i j : Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun AP : Fields × Fields => linearC AP.1 AP.2 a b 0 i j) := by
    unfold linearC cov
    exact ((contDiff_const.add (hbr (hA i) contDiff_const)).sub
      (contDiff_const.add (hbr (hA j) contDiff_const))).sub
        (hbr contDiff_const (hP j)) |>.sub (hbr (hP i) contDiff_const)
  have hb (i j : Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun AP : Fields × Fields => linearB AP.1 AP.2 a b 0 i j) := by
    unfold linearB cov
    exact ((contDiff_const.add (hbr (hA i) contDiff_const)).sub
      (contDiff_const.add (hbr (hA j) contDiff_const))).add
        (hbr contDiff_const (hP j)) |>.sub (hbr contDiff_const (hP i))
  have hh (i j : Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun AP : Fields × Fields => hodge (linearB AP.1 AP.2 a b 0) i j) := by
    fin_cases i <;> fin_cases j <;>
      simp only [hodge, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;>
      first | exact contDiff_const | exact hb _ _ | exact (hb _ _).neg
  have hq (i j : Fin 4) : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun AP : Fields × Fields => linearQ AP.1 AP.2 a b 0 0 i j) :=
    (hc i j).add (hh i j)
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun AP : Fields × Fields => linearG AP.1 AP.2 a b 0) := by
    unfold linearG cov
    exact (((contDiff_const.add (hbr (hA 0) contDiff_const)).add
      (hbr contDiff_const (hP 0))).add
        ((contDiff_const.add (hbr (hA 1) contDiff_const)).add
          (hbr contDiff_const (hP 1))) |>.add
        ((contDiff_const.add (hbr (hA 2) contDiff_const)).add
          (hbr contDiff_const (hP 2))) |>.add
        ((contDiff_const.add (hbr (hA 3) contDiff_const)).add
          (hbr contDiff_const (hP 3)))).neg
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun AP : Fields × Fields => gaugeS AP.1 AP.2 a b 0) := by
    unfold gaugeS cov
    exact (((contDiff_const.add (hbr (hA 0) contDiff_const)).add
      (hbr (hP 0) contDiff_const)).add
        ((contDiff_const.add (hbr (hA 1) contDiff_const)).add
          (hbr (hP 1) contDiff_const)) |>.add
        ((contDiff_const.add (hbr (hA 2) contDiff_const)).add
          (hbr (hP 2) contDiff_const)) |>.add
        ((contDiff_const.add (hbr (hA 3) contDiff_const)).add
          (hbr (hP 3) contDiff_const)))
  apply contDiff_pi.mp (i := k)
  fin_cases r <;>
    simp only [KWA3StaticTimeSplit.normalize, orderedRows, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    first | exact hs | exact hq _ _ | exact hg.neg | exact (hq _ _).neg

theorem background_smooth (d : Data) (hs : ScalarSmooth d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => ((staticSliceBackground d).1 z,
        (staticSliceBackground d).2 z)) spatialH := by
  have hA : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => (staticSliceBackground d).1 z) spatialH :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (backgroundA_smooth d hs i))
  have hP : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => (staticSliceBackground d).2 z) spatialH :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (backgroundP_smooth d hs i))
  exact hA.prodMk hP

set_option maxHeartbeats 800000 in
theorem potential_component_smooth (d : Data) (hs : ScalarSmooth d)
    (u : FieldValue) (r : Fin 8) (k : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => KerRealStep5RowA1LiteralSystemSmoothValue792.V d z u (r,k))
        spatialH := by
  simp only [KerRealStep5RowA1LiteralSystemSmoothValue792.V_apply, pack_component,
    KWE3JetRows168.Vrow]
  have h := (row_polynomial_smooth (fun i k => u (0,i,k))
    (fun i k => u (1,i,k)) r k).comp_contDiffOn (background_smooth d hs)
  simpa only [Function.comp_def] using h

theorem potential_apply_smooth (d : Data) (hs : ScalarSmooth d) (u : FieldValue) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint => KerRealStep5RowA1LiteralSystemSmoothValue792.V d z u)
        spatialH := by
  apply (contDiffOn_piLp (2 : ENNReal)).mpr
  intro rk
  exact potential_component_smooth d hs u rk.1 rk.2

theorem potential_contDiffOn (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (KerRealStep5RowA1LiteralSystemSmoothValue792.V d) KWA3SliceCore.spatialH := by
  exact contDiffOn_clm_apply.mpr (potential_apply_smooth d hs.1)

end KerRealA1SmoothPotential846
