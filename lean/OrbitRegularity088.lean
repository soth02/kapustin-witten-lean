/-
Packet 088, lane C: regularity of the frame-corrected orbit `G088` and of its spatial
partial derivative `D088`, and the two ENDPOINT identities at `theta = 0` and
`theta = 2*pi`, valid for EVERY ambient spatial point.

Nothing here uses any Hilbert-norm isometry for `Uc066`: the fibre norm is the default
Pi (supremum) norm.  The only inputs are the accepted smoothness of `complexAt070`, the
accepted joint smoothness of `rot070`, the accepted Rodrigues row form of `Uc066`, and
the accepted `slotFDeriv` calculus of packet 082.
-/
import CompactData088
import JointSmooth082
import ProjectionAction081

set_option autoImplicit false

noncomputable section

namespace KWOrbit088

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087
open scoped ContDiff

/-! ### 1. Joint smoothness of the orbit. -/

/-- **Joint smoothness of the frame-corrected orbit** in the angle and the spatial point. -/
theorem contDiff_G088 (p : Pair084) (hp : PairCore084 p) :
    ContDiff ℝ ∞ (KWCompact088.G088 p) := by
  have hp' : SliceCore p.1 ∧ SliceCore p.2 := hp
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint => complexAt070 p.1 p.2 (rot070 q.1 q.2)) :=
    (contDiff_complexAt070 p.1 p.2 hp'.1 hp'.2).comp KWJoint082.contDiff_rot082
  have hJ : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint =>
        KWPole066.Jc066 (complexAt070 p.1 p.2 (rot070 q.1 q.2))) :=
    KWPole066.Jc066.contDiff.comp hg
  have hJJ : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint =>
        KWPole066.Jc066 (KWPole066.Jc066 (complexAt070 p.1 p.2 (rot070 q.1 q.2)))) :=
    KWPole066.Jc066.contDiff.comp hJ
  have hgi : ∀ i : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint => complexAt070 p.1 p.2 (rot070 q.1 q.2) i) :=
    fun i => contDiff_pi.mp hg i
  have hJi : ∀ i : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint =>
        KWPole066.Jc066 (complexAt070 p.1 p.2 (rot070 q.1 q.2)) i) :=
    fun i => contDiff_pi.mp hJ i
  have hJJi : ∀ i : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint =>
        KWPole066.Jc066 (KWPole066.Jc066 (complexAt070 p.1 p.2 (rot070 q.1 q.2))) i) :=
    fun i => contDiff_pi.mp hJJ i
  have hsin : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint => ((Real.sin (-q.1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_fst.neg)
  have hcos : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint => ((1 - Real.cos (-q.1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (Real.contDiff_cos.comp contDiff_fst.neg))
  have hfin : KWCompact088.G088 p
      = fun q : ℝ × SpatialPoint => fun i =>
          complexAt070 p.1 p.2 (rot070 q.1 q.2) i
            + (Real.sin (-q.1) : ℂ)
                * KWPole066.Jc066 (complexAt070 p.1 p.2 (rot070 q.1 q.2)) i
            + ((1 - Real.cos (-q.1) : ℝ) : ℂ)
                * KWPole066.Jc066
                    (KWPole066.Jc066 (complexAt070 p.1 p.2 (rot070 q.1 q.2))) i := by
    funext q
    simp only [KWCompact088.G088, KWKernel087.O087]
    rw [KWJoint082.Uc066_jc082]
  rw [hfin]
  refine contDiff_pi.mpr (fun i => ?_)
  exact ((hgi i).add (hsin.mul (hJi i))).add (hcos.mul (hJJi i))

/-! ### 2. Continuity of the spatial partial derivative. -/

/-- **The spatial partial derivative of the orbit is continuous in (angle, point).** -/
theorem continuous_D088 (p : Pair084) (hp : PairCore084 p) :
    Continuous (KWCompact088.D088 p) := by
  show Continuous (fun q : ℝ × SpatialPoint =>
    KWSmooth082.slotFDeriv (KWCompact088.G088 p) q)
  exact (KWSmooth082.contDiff_slotFDeriv (KWCompact088.G088 p)
    (contDiff_G088 p hp)).continuous

/-! ### 3. The two endpoints of the orbit. -/

/-- The literal rotation by angle `0` is the identity. -/
theorem rot070_zero_angle088 (z : SpatialPoint) : rot070 0 z = z := by
  funext i
  fin_cases i <;> simp [KWActual070.rot070]

/-- The literal rotation by angle `2*pi` is the identity. -/
theorem rot070_twoPi_angle088 (z : SpatialPoint) : rot070 (2 * Real.pi) z = z := by
  funext i
  fin_cases i <;>
    simp [KWActual070.rot070, Real.cos_two_pi, Real.sin_two_pi]

/-- The complexified rotation at angle `0` is the identity. -/
theorem uc066_zero088 (X : Fin 24 → ℂ) : KWPole066.Uc066 0 X = X := by
  funext i
  rw [KWProjectionAction081.uc_row081]
  simp

/-- The complexified rotation at angle `-(2*pi)` is the identity. -/
theorem uc066_negTwoPi088 (X : Fin 24 → ℂ) :
    KWPole066.Uc066 (-(2 * Real.pi)) X = X := by
  funext i
  rw [KWProjectionAction081.uc_row081, Real.sin_neg, Real.cos_neg, Real.sin_two_pi,
    Real.cos_two_pi]
  simp

/-- **Endpoint `theta = 0`:** the orbit starts at the original actual field. -/
theorem G088_zero088 (p : Pair084) (z : SpatialPoint) :
    KWCompact088.G088 p (0, z) = KWCompact088.F088 p z := by
  simp only [KWCompact088.G088, KWKernel087.O087, KWCompact088.F088, neg_zero,
    rot070_zero_angle088]
  exact uc066_zero088 _

/-- **Endpoint `theta = 2*pi`:** the orbit returns to the original actual field. -/
theorem G088_twoPi088 (p : Pair084) (z : SpatialPoint) :
    KWCompact088.G088 p (2 * Real.pi, z) = KWCompact088.F088 p z := by
  simp only [KWCompact088.G088, KWKernel087.O087, KWCompact088.F088,
    rot070_twoPi_angle088]
  exact uc066_negTwoPi088 _

/-! ### 4. The endpoint derivative identities. -/

/-- The spatial slice of the orbit at angle `0` IS the original field. -/
theorem slice_zero088 (p : Pair084) :
    (fun w : SpatialPoint => KWCompact088.G088 p (0, w)) = KWCompact088.F088 p := by
  funext w
  exact G088_zero088 p w

/-- The spatial slice of the orbit at angle `2*pi` IS the original field. -/
theorem slice_twoPi088 (p : Pair084) :
    (fun w : SpatialPoint => KWCompact088.G088 p (2 * Real.pi, w))
      = KWCompact088.F088 p := by
  funext w
  exact G088_twoPi088 p w

/-- `D088 p (0, z)` is a Frechet derivative of the original field at `z`. -/
theorem hasFDerivAt_F088_zero088 (p : Pair084) (hp : PairCore084 p) (z : SpatialPoint) :
    HasFDerivAt (KWCompact088.F088 p) (KWCompact088.D088 p (0, z)) z := by
  have h := KWSmooth082.hasFDerivAt_slot (KWCompact088.G088 p) (contDiff_G088 p hp) 0 z
  rw [slice_zero088 p] at h
  exact h

/-- `D088 p (2*pi, z)` is a Frechet derivative of the original field at `z`. -/
theorem hasFDerivAt_F088_twoPi088 (p : Pair084) (hp : PairCore084 p) (z : SpatialPoint) :
    HasFDerivAt (KWCompact088.F088 p) (KWCompact088.D088 p (2 * Real.pi, z)) z := by
  have h := KWSmooth082.hasFDerivAt_slot (KWCompact088.G088 p) (contDiff_G088 p hp)
    (2 * Real.pi) z
  rw [slice_twoPi088 p] at h
  exact h

/-- **The original actual field is differentiable everywhere.** -/
theorem differentiable_F088 (p : Pair084) (hp : PairCore084 p) :
    Differentiable ℝ (KWCompact088.F088 p) :=
  fun z => (hasFDerivAt_F088_zero088 p hp z).differentiableAt

/-- **Endpoint derivative at `theta = 0`,** at EVERY ambient spatial point. -/
theorem D088_zero088 (p : Pair084) (hp : PairCore084 p) (z : SpatialPoint) :
    KWCompact088.D088 p (0, z) = fderiv ℝ (KWCompact088.F088 p) z :=
  ((hasFDerivAt_F088_zero088 p hp z).fderiv).symm

/-- **Endpoint derivative at `theta = 2*pi`,** at EVERY ambient spatial point. -/
theorem D088_twoPi088 (p : Pair084) (hp : PairCore084 p) (z : SpatialPoint) :
    KWCompact088.D088 p (2 * Real.pi, z) = fderiv ℝ (KWCompact088.F088 p) z :=
  ((hasFDerivAt_F088_twoPi088 p hp z).fderiv).symm

end KWOrbit088

end

#print axioms KWOrbit088.contDiff_G088
#print axioms KWOrbit088.continuous_D088
#print axioms KWOrbit088.G088_zero088
#print axioms KWOrbit088.G088_twoPi088
#print axioms KWOrbit088.differentiable_F088
#print axioms KWOrbit088.D088_zero088
#print axioms KWOrbit088.D088_twoPi088
