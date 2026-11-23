/-
Packet 082 parent module: the joint smoothness of the phased orbit map.

This discharges the last premise of the projected-core theorem, namely
`ContDiff ℝ ∞ (fun p : ℝ × SpatialPoint => Xi066 (-p.1) (complexAt070 vR vI (rot070 p.1 p.2)))`.
Route: the accepted finite closed form `Xi066_eq_finite066` turns the Banach-algebra
exponential into the accepted `Uc066`, which is rewritten as a trigonometric polynomial in the
bundled continuous linear generator `Jc066`.  Smoothness is then elementary.
-/
import ProjectionData082

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWJoint082

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open scoped ContDiff

/-- Recombining real and imaginary parts of a real-linear combination of three complex
numbers. -/
theorem cplx_recombine082 (a b c : ℂ) (s t : ℝ) :
    ((a.re + s * b.re + t * c.re : ℝ) : ℂ)
        + Complex.I * ((a.im + s * b.im + t * c.im : ℝ) : ℂ)
      = a + (s : ℂ) * b + (t : ℂ) * c := by
  apply Complex.ext <;> simp

/-- **The accepted complexified rotation as a trigonometric polynomial in `Jc066`.** -/
theorem Uc066_jc082 (φ : ℝ) (z : Fin 24 → ℂ) :
    KWPole066.Uc066 φ z
      = fun i => z i + (Real.sin φ : ℂ) * KWPole066.Jc066 z i
          + ((1 - Real.cos φ : ℝ) : ℂ) * KWPole066.Jc066 (KWPole066.Jc066 z) i := by
  funext i
  have h1 : KWPole065.J065 (KWPole066.re066 z) = KWPole066.re066 (KWPole066.Jc066 z) :=
    (KWPole066.Jc066_re066 z).symm
  have h2 : KWPole065.J065 (KWPole066.im066 z) = KWPole066.im066 (KWPole066.Jc066 z) :=
    (KWPole066.Jc066_im066 z).symm
  have h3 : KWPole065.J065 (KWPole066.re066 (KWPole066.Jc066 z))
      = KWPole066.re066 (KWPole066.Jc066 (KWPole066.Jc066 z)) :=
    (KWPole066.Jc066_re066 (KWPole066.Jc066 z)).symm
  have h4 : KWPole065.J065 (KWPole066.im066 (KWPole066.Jc066 z))
      = KWPole066.im066 (KWPole066.Jc066 (KWPole066.Jc066 z)) :=
    (KWPole066.Jc066_im066 (KWPole066.Jc066 z)).symm
  simp only [KWPole066.Uc066, KWPole066.complexify066, KWPole065.U065, h1, h2, h3, h4,
    KWPole066.re066, KWPole066.im066]
  exact cplx_recombine082 (z i) (KWPole066.Jc066 z i) (KWPole066.Jc066 (KWPole066.Jc066 z) i)
    (Real.sin φ) (1 - Real.cos φ)

/-- **Joint smoothness of the frozen phase action.**  If the angle `a` and the field `g` are
smooth in the parameter, so is `fun p => Xi066 (a p) (g p)`. -/
theorem contDiff_xi082 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F → ℝ) (g : F → Fin 24 → ℂ)
    (ha : ContDiff ℝ (∞ : WithTop ℕ∞) a) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => KWPole066.Xi066 (a p) (g p)) := by
  have hgi : ∀ i : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => g p i) :=
    fun i => contDiff_pi.mp hg i
  have hJ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => KWPole066.Jc066 (g p)) :=
    KWPole066.Jc066.contDiff.comp hg
  have hJJ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => KWPole066.Jc066 (KWPole066.Jc066 (g p))) :=
    KWPole066.Jc066.contDiff.comp hJ
  have hJi : ∀ i : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => KWPole066.Jc066 (g p) i) :=
    fun i => contDiff_pi.mp hJ i
  have hJJi : ∀ i : Fin 24,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => KWPole066.Jc066 (KWPole066.Jc066 (g p)) i) :=
    fun i => contDiff_pi.mp hJJ i
  have hsin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => ((Real.sin (a p) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp ha)
  have hcos : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => ((1 - Real.cos (a p) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (Real.contDiff_cos.comp ha))
  have hphase : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => KWPole066.Phase066 (a p)) := by
    have : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p => ((a p : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const
    simpa [KWPole066.Phase066] using Complex.contDiff_exp.comp this
  have hfin : (fun p => KWPole066.Xi066 (a p) (g p))
      = fun p => fun i => (g p i + (Real.sin (a p) : ℂ) * KWPole066.Jc066 (g p) i
          + ((1 - Real.cos (a p) : ℝ) : ℂ) * KWPole066.Jc066 (KWPole066.Jc066 (g p)) i)
            * KWPole066.Phase066 (a p) := by
    funext p
    rw [KWPole066.Xi066_eq_finite066, Uc066_jc082]
  rw [hfin]
  refine contDiff_pi.mpr (fun i => ?_)
  exact (((hgi i).add (hsin.mul (hJi i))).add (hcos.mul (hJJi i))).mul hphase

/-- Joint smoothness of the literal rotation in angle AND point. -/
theorem contDiff_rot082 :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × SpatialPoint => rot070 p.1 p.2) := by
  have hsnd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × SpatialPoint => p.2) := contDiff_snd
  have h0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × SpatialPoint => p.2 0) :=
    contDiff_pi.mp hsnd 0
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × SpatialPoint => p.2 1) :=
    contDiff_pi.mp hsnd 1
  have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × SpatialPoint => p.2 2) :=
    contDiff_pi.mp hsnd 2
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × SpatialPoint => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : ℝ × SpatialPoint => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  refine contDiff_pi.mpr (fun i => ?_)
  match i with
  | 0 =>
    have he : (fun p : ℝ × SpatialPoint => rot070 p.1 p.2 0)
        = fun p : ℝ × SpatialPoint => Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1 := by
      funext p; exact rot070_zero p.1 p.2
    rw [he]; exact (hc.mul h0).sub (hs.mul h1)
  | 1 =>
    have he : (fun p : ℝ × SpatialPoint => rot070 p.1 p.2 1)
        = fun p : ℝ × SpatialPoint => Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1 := by
      funext p; exact rot070_one p.1 p.2
    rw [he]; exact (hs.mul h0).add (hc.mul h1)
  | 2 =>
    have he : (fun p : ℝ × SpatialPoint => rot070 p.1 p.2 2)
        = fun p : ℝ × SpatialPoint => p.2 2 := by
      funext p; exact rot070_two p.1 p.2
    rw [he]; exact h2

/-- **The last premise, discharged.** -/
theorem contDiff_joint082 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × SpatialPoint =>
        KWPole066.Xi066 (-p.1) (complexAt070 vR vI (rot070 p.1 p.2))) := by
  exact contDiff_xi082 (fun p : ℝ × SpatialPoint => -p.1)
    (fun p : ℝ × SpatialPoint => complexAt070 vR vI (rot070 p.1 p.2))
    contDiff_fst.neg
    ((contDiff_complexAt070 vR vI hR hI).comp contDiff_rot082)

end KWJoint082
