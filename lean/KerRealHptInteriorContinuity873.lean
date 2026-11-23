import KerRealStep5RowA1SmoothRepresentative784
import KerRealA1SmoothPotential846
import Mathlib.Analysis.Calculus.Deriv.Pi

set_option autoImplicit false
noncomputable section
open scoped ContDiff ENNReal

namespace KerRealHptInteriorContinuity873
open KWA3StaticSlices KWA3SliceCore KWSequential713
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWA3OutputL2

/-- The literal totalized coordinate derivative is the genuine ambient derivative
at every interior differentiability point. No boundary derivative is asserted. -/
theorem spatialCoordDeriv_eq_fderiv (f : SpatialPoint → ℝ) (z : SpatialPoint)
    (j : Fin 3) (hf : DifferentiableAt ℝ f z) :
    spatialCoordDeriv f z j = fderiv ℝ f z (Pi.single j 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  have h : HasDerivAt (fun s => f (Function.update z j s))
      (fderiv ℝ f z (Pi.single j 1)) (z j) :=
    hf'.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))
  exact h.deriv

theorem spatialCoordDeriv_continuousOn (f : SpatialPoint → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (j : Fin 3) :
    ContinuousOn (fun z => spatialCoordDeriv f z j) spatialH := by
  have h := (contDiffOn_infty_iff_fderiv_of_isOpen
    KWE3WeakGrad186.spatialH_isOpen).mp hf
  apply (h.2.continuousOn.clm_apply (continuousOn_const (c := Pi.single j 1))).congr
  intro z hz
  exact spatialCoordDeriv_eq_fderiv f z j
    ((h.1 z hz).differentiableAt (KWE3WeakGrad186.spatialH_isOpen.mem_nhds hz))

theorem sliceJets_continuousOn (a : SliceField)
    (ha : ∀ i k, ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => a z i k) spatialH) :
    ContinuousOn (sliceJets a) spatialH := by
  apply continuousOn_pi.mpr
  intro axis
  refine Fin.cases ?_ (fun j => ?_) axis
  · exact continuousOn_const
  · apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro k
    exact spatialCoordDeriv_continuousOn _ (ha i k) j

theorem bracket_continuousOn {a b : SpatialPoint → Vec}
    (ha : ContinuousOn a spatialH) (hb : ContinuousOn b spatialH) :
    ContinuousOn (fun z => bracket (a z) (b z)) spatialH := by
  apply continuousOn_pi.mpr
  intro k
  have ha' := continuousOn_pi.mp ha
  have hb' := continuousOn_pi.mp hb
  fin_cases k <;> simp only [bracket, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] <;> exact ((ha' _).mul (hb' _)).sub ((ha' _).mul (hb' _))

/-- Direct finite-row assembly; all six arrays are allowed to vary with z. -/
theorem normalizedRows_continuousOn (A P a b : SpatialPoint → Fields)
    (da db : SpatialPoint → Jets)
    (hA : ContinuousOn A spatialH) (hP : ContinuousOn P spatialH)
    (ha : ContinuousOn a spatialH) (hb : ContinuousOn b spatialH)
    (hda : ContinuousOn da spatialH) (hdb : ContinuousOn db spatialH) :
    ContinuousOn (fun z => KWA3StaticTimeSplit.normalize
      (orderedRows (A z) (P z) (a z) (b z) (da z) (db z))) spatialH := by
  have hA' := continuousOn_pi.mp hA
  have hP' := continuousOn_pi.mp hP
  have ha' := continuousOn_pi.mp ha
  have hb' := continuousOn_pi.mp hb
  have hda' (i j : Fin 4) := continuousOn_pi.mp (continuousOn_pi.mp hda i) j
  have hdb' (i j : Fin 4) := continuousOn_pi.mp (continuousOn_pi.mp hdb i) j
  have hca (i j : Fin 4) : ContinuousOn
      (fun z => cov (A z) (a z) (da z) i j) spatialH :=
    (hda' i j).add (bracket_continuousOn (hA' i) (ha' j))
  have hcb (i j : Fin 4) : ContinuousOn
      (fun z => cov (A z) (b z) (db z) i j) spatialH :=
    (hdb' i j).add (bracket_continuousOn (hA' i) (hb' j))
  have hc (i j : Fin 4) : ContinuousOn
      (fun z => linearC (A z) (P z) (a z) (b z) (da z) i j) spatialH :=
    (((hca i j).sub (hca j i)).sub (bracket_continuousOn (hb' i) (hP' j))).sub
      (bracket_continuousOn (hP' i) (hb' j))
  have hbl (i j : Fin 4) : ContinuousOn
      (fun z => linearB (A z) (P z) (a z) (b z) (db z) i j) spatialH :=
    (((hcb i j).sub (hcb j i)).add (bracket_continuousOn (ha' i) (hP' j))).sub
      (bracket_continuousOn (ha' j) (hP' i))
  have hh (i j : Fin 4) : ContinuousOn
      (fun z => hodge (linearB (A z) (P z) (a z) (b z) (db z)) i j) spatialH := by
    fin_cases i <;> fin_cases j <;>
      simp only [hodge, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;>
      first | exact continuousOn_const | exact hbl _ _ | exact (hbl _ _).neg
  have hq (i j : Fin 4) : ContinuousOn
      (fun z => linearQ (A z) (P z) (a z) (b z) (da z) (db z) i j) spatialH :=
    (hc i j).add (hh i j)
  have hg : ContinuousOn
      (fun z => linearG (A z) (P z) (a z) (b z) (db z)) spatialH := by
    exact (((((hcb 0 0).add (bracket_continuousOn (ha' 0) (hP' 0))).add
      ((hcb 1 1).add (bracket_continuousOn (ha' 1) (hP' 1)))).add
      ((hcb 2 2).add (bracket_continuousOn (ha' 2) (hP' 2)))).add
      ((hcb 3 3).add (bracket_continuousOn (ha' 3) (hP' 3)))).neg
  have hs : ContinuousOn
      (fun z => gaugeS (A z) (P z) (a z) (b z) (da z)) spatialH := by
    exact ((((hca 0 0).add (bracket_continuousOn (hP' 0) (hb' 0))).add
      ((hca 1 1).add (bracket_continuousOn (hP' 1) (hb' 1)))).add
      ((hca 2 2).add (bracket_continuousOn (hP' 2) (hb' 2)))).add
      ((hca 3 3).add (bracket_continuousOn (hP' 3) (hb' 3)))
  apply continuousOn_pi.mpr
  intro r
  fin_cases r <;>
    simp only [KWA3StaticTimeSplit.normalize, orderedRows, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    first | exact hs | exact hq _ _ | exact hg.neg | exact (hq _ _).neg

/-- Stronger bookkeeping form: only the original scalar smoothness is used. -/
theorem Hpt_decode_continuousOn_scalar (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (g : SpatialPoint → FieldValue)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH) :
    ContinuousOn (KWE3HExt146.Hpt d (decode g)) spatialH := by
  have hgi := (contDiffOn_piLp (2 : ENNReal)).mp hg
  have ha (i : Fin 4) (k : Fin 3) : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => (decode g).1 z i k) spatialH := hgi (0,i,k)
  have hb (i : Fin 4) (k : Fin 3) : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => (decode g).2 z i k) spatialH := hgi (1,i,k)
  have hA : ContinuousOn (staticSliceBackground d).1 spatialH :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr
      (fun k => (KerRealA1SmoothPotential846.backgroundA_smooth d hs i k).continuousOn))
  have hP : ContinuousOn (staticSliceBackground d).2 spatialH :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr
      (fun k => (KerRealA1SmoothPotential846.backgroundP_smooth d hs i k).continuousOn))
  have hrows := normalizedRows_continuousOn _ _ _ _ _ _ hA hP
    (continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun k => (ha i k).continuousOn)))
    (continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (fun k => (hb i k).continuousOn)))
    (sliceJets_continuousOn _ ha) (sliceJets_continuousOn _ hb)
  exact packMap.continuous.comp_continuousOn hrows

theorem Hpt_decode_continuousOn (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (g : KWA3StaticSlices.SpatialPoint → KWSequential713.FieldValue)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g KWA3SliceCore.spatialH) :
    ContinuousOn (KWE3HExt146.Hpt d (KWSequential713.decode g))
      KWA3SliceCore.spatialH :=
  Hpt_decode_continuousOn_scalar d hs.1 g hg

end KerRealHptInteriorContinuity873
