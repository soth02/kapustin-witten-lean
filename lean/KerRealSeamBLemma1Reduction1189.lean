import KerRealPlanarDbarAssembly1179
import KerRealJoinObjects796

/-!
# J10 seam (b) unit U5 (Written 1174 PROOF Lemma 1, direction ⇐), Lean (1189)

U5: a C^∞ section of `phi f` at one height `y1 > 0` gives `PairSmooth (phi f)`.

Kernel content of this module:
* `Fibre1172ii`: verbatim restatement of the premise-free 1183 contract definition (contract src :85-90).
* `phi_split1189` (step (i)): `phi f z = phi f ![z 0, z 1, y1] + ∫ s in y1..z 2, sliceE f (liftHeight z s)` on `spatialH`,
  from `Fibre1172ii` and `intervalIntegral.integral_add_adjacent_intervals`.
* `sliceE_contDiffOn1189` (step (iii) input): the slice integrand is C^∞ on `spatialH` from `hf`.
* `seamB_pairSmooth_of_section_of_param1189`: U5 from the single named, f-free, premise-free Prop
  `ParamPrimitiveSmooth1189` (smoothness of `z ↦ ∫ s in y1..z 2, H (liftHeight z s)` on `spatialH` for `H` C^∞ on
  `spatialH` and `y1 > 0`).  This Prop is the unit's single open residual (split rule of the frozen plan).
This module does NOT import the 1183 contract (not a supplier).
-/

set_option autoImplicit false

namespace KerRealSeamBLemma1Reduction1189

open MeasureTheory Set

/-- Verbatim restatement of the premise-free contract definition `KerRealSeamBPort1183.Fibre1172ii`
(1183 src :85-90; PRINTS.txt:124-131). -/
def Fibre1172ii (f : KWJoinObjects796.Field) : Prop :=
  ∀ q : Fin 2 → ℝ, ∀ y : ℝ, 0 < y →
    IntervalIntegrable
      (fun s => KWJoinObjects796.pair (KWJoinObjects796.co 2 3 f (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint))
        (KWJoinObjects796.co 2 2 f (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint)))
      MeasureTheory.volume 0 y

/-- The slice integrand of `phi f` (the lambda inside `KWJoinObjects796.phi`, PRINTS 1183 :2-4). -/
noncomputable def sliceE (f : KWJoinObjects796.Field) :
    KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue :=
  fun q => KWJoinObjects796.pair (KWJoinObjects796.co 2 3 f q) (KWJoinObjects796.co 2 2 f q)

/-- The single open residual (f-free, premise-free): local parametric-primitive smoothness above a positive base
height.  For `H` C^∞ on the open half-space and `y1 > 0`, the vertical primitive from `y1` to the height of `z`
is C^∞ on the open half-space. -/
def ParamPrimitiveSmooth1189 : Prop :=
  ∀ (H : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue) (y1 : ℝ), 0 < y1 →
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) H KWA3SliceCore.spatialH →
    ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun z : KWA3StaticSlices.SpatialPoint => ∫ s in y1..z 2, H (KWSequential713.liftHeight z s))
      KWA3SliceCore.spatialH

/-- `phi f` is the primitive of `sliceE f` (definitional). -/
theorem phi_eq_primitive1189 (f : KWJoinObjects796.Field) :
    KWJoinObjects796.phi f = KWSequential713.primitive (sliceE f) := rfl

/-- Step (i): interval additivity on `spatialH`. -/
theorem phi_split1189 (f : KWJoinObjects796.Field) (hF : Fibre1172ii f) (y1 : ℝ) (hy1 : 0 < y1)
    (z : KWA3StaticSlices.SpatialPoint) (hz : z ∈ KWA3SliceCore.spatialH) :
    KWJoinObjects796.phi f z =
      KWJoinObjects796.phi f (![z 0, z 1, y1] : KWA3StaticSlices.SpatialPoint) +
        ∫ s in y1..z 2, sliceE f (KWSequential713.liftHeight z s) := by
  have hz2 : 0 < z 2 := hz
  have h1 : IntervalIntegrable (fun s => sliceE f (KWSequential713.liftHeight z s)) volume 0 y1 :=
    hF ![z 0, z 1] y1 hy1
  have h2 : IntervalIntegrable (fun s => sliceE f (KWSequential713.liftHeight z s)) volume 0 (z 2) :=
    hF ![z 0, z 1] (z 2) hz2
  have key := intervalIntegral.integral_add_adjacent_intervals h1 (h1.symm.trans h2)
  have hsecEq : KWJoinObjects796.phi f (![z 0, z 1, y1] : KWA3StaticSlices.SpatialPoint) =
      ∫ s in (0 : ℝ)..y1, sliceE f (KWSequential713.liftHeight z s) := rfl
  have hphiEq : KWJoinObjects796.phi f z =
      ∫ s in (0 : ℝ)..z 2, sliceE f (KWSequential713.liftHeight z s) := rfl
  rw [hphiEq, hsecEq, key]

/-- The slice integrand is C^∞ on `spatialH` (from `hf`; `co` is an inner product with a constant vector and
`pair` is the `EuclideanSpace` packing). -/
theorem sliceE_contDiffOn1189 (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f KWA3SliceCore.spatialH) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (sliceE f) KWA3SliceCore.spatialH := by
  have hco : ∀ k : ℕ, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun z => KWJoinObjects796.co 2 k f z) KWA3SliceCore.spatialH := by
    intro k
    first
      | exact ContDiffOn.inner ℝ hf contDiffOn_const
      | exact hf.inner contDiffOn_const
  refine (contDiffOn_piLp 2).2 (fun i => ?_)
  fin_cases i
  · first
      | exact hco 3
      | simpa [sliceE, KWJoinObjects796.pair] using hco 3
  · first
      | exact hco 2
      | simpa [sliceE, KWJoinObjects796.pair] using hco 2

/-- The horizontal projection `z ↦ ![z 0, z 1]` is C^∞. -/
theorem horizProj_contDiff1189 :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : KWA3StaticSlices.SpatialPoint => (![z 0, z 1] : Fin 2 → ℝ)) := by
  refine contDiff_pi.2 (fun i => ?_)
  fin_cases i
  · first
      | exact contDiff_apply ℝ ℝ (0 : Fin 3)
      | exact contDiff_apply (0 : Fin 3)
      | simpa using (contDiff_apply ℝ ℝ (0 : Fin 3) : ContDiff ℝ (↑(⊤ : ℕ∞)) fun z : Fin 3 → ℝ => z 0)
  · first
      | exact contDiff_apply ℝ ℝ (1 : Fin 3)
      | exact contDiff_apply (1 : Fin 3)
      | simpa using (contDiff_apply ℝ ℝ (1 : Fin 3) : ContDiff ℝ (↑(⊤ : ℕ∞)) fun z : Fin 3 → ℝ => z 1)

/-- Step (ii): the section at height `y1`, read as a function on space, is C^∞. -/
theorem section_comp_contDiff1189 (f : KWJoinObjects796.Field) (y1 : ℝ)
    (hsec : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun q : Fin 2 → ℝ => KWJoinObjects796.phi f (![q 0, q 1, y1] : KWA3StaticSlices.SpatialPoint))) :
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun z : KWA3StaticSlices.SpatialPoint =>
        KWJoinObjects796.phi f (![z 0, z 1, y1] : KWA3StaticSlices.SpatialPoint)) := by
  have h := hsec.comp horizProj_contDiff1189
  have e : ((fun q : Fin 2 → ℝ => KWJoinObjects796.phi f (![q 0, q 1, y1] : KWA3StaticSlices.SpatialPoint)) ∘
      (fun z : KWA3StaticSlices.SpatialPoint => (![z 0, z 1] : Fin 2 → ℝ))) =
      (fun z : KWA3StaticSlices.SpatialPoint =>
        KWJoinObjects796.phi f (![z 0, z 1, y1] : KWA3StaticSlices.SpatialPoint)) := by
    funext z
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [e] at h
  exact h

/-- U5 (1174 PROOF Lemma 1, ⇐), hypothesis-first: from the single residual `ParamPrimitiveSmooth1189`. -/
theorem seamB_pairSmooth_of_section_of_param1189 (hP : ParamPrimitiveSmooth1189)
    (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f KWA3SliceCore.spatialH) (hF : Fibre1172ii f) (y1 : ℝ) (hy1 : 0 < y1)
    (hsec : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun q : Fin 2 → ℝ => KWJoinObjects796.phi f (![q 0, q 1, y1] : KWA3StaticSlices.SpatialPoint))) :
    KWSequential713.PairSmooth (KWJoinObjects796.phi f) := by
  have hT := hP (sliceE f) y1 hy1 (sliceE_contDiffOn1189 f hf)
  have hS := section_comp_contDiff1189 f y1 hsec
  have hsum : ContDiffOn ℝ (↑(⊤ : ℕ∞))
      (fun z : KWA3StaticSlices.SpatialPoint =>
        KWJoinObjects796.phi f (![z 0, z 1, y1] : KWA3StaticSlices.SpatialPoint) +
          ∫ s in y1..z 2, sliceE f (KWSequential713.liftHeight z s)) KWA3SliceCore.spatialH :=
    hS.contDiffOn.add hT
  have hfin : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (KWJoinObjects796.phi f) KWA3SliceCore.spatialH :=
    hsum.congr (fun z hz => phi_split1189 f hF y1 hy1 z hz)
  exact hfin

end KerRealSeamBLemma1Reduction1189
