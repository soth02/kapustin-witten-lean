/-
Packet 084, lane C: the CORE and SUPPORT clauses of the integer-winding projected pair.

This is the packet-082 support+core argument generalised from the single winding index `1`
to EVERY integer `m`, with the compact carrier held fixed at the frozen `K084 p`, which
depends on the input pair only and never on `m`.

Route, unchanged from 082 except that the fibre action is the frozen `Xi084 m`:

* smoothness: the frozen `Xi084 m` is jointly `C^∞` in the angle and the fibre vector
  (`contDiff_xi084`, proved from the accepted trigonometric-polynomial form
  `KWJoint082.Uc066_jc082` of `Uc066` and smoothness of `Phase066`), hence the integrand of
  the frozen average is jointly `C^∞`, hence the accepted all-order averaging theorem
  `KWSmooth082.contDiff_phiAverage_smul` makes `P084 m F` smooth;
* support: `Xi084 m a 0 = 0`, so the frozen average vanishes at every point whose whole
  `[0, 2π]` orbit misses the union of the two input topological supports; that union's
  accepted orbit saturation `KWSupport082.saturate082` IS the frozen `K084 p`, and it is
  compact (hence closed) and inside `spatialH`.  The set does not mention `m`, so the SAME
  carrier serves every winding index.

No `sorry`, no custom axiom, no hypothesis beyond `PairCore084 p`.
-/
import IntegerData084
import JointSmooth082
import SmoothAverage082
import ProjectionConsumer082

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWCore084

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-! ## 1. Joint smoothness of the integer-winding fibre action. -/

/-- The literal slot form of the frozen integer-winding action. -/
theorem xi084_apply (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) (i : Fin 24) :
    Xi084 m θ X i = KWPole066.Uc066 θ X i * KWPole066.Phase066 ((m : ℝ) * θ) := rfl

/-- **Joint smoothness of the frozen integer-winding phase action.**  If the angle `a` and the
fibre vector `g` are smooth in the parameter, so is `fun q => Xi084 m (a q) (g q)`.  The
integer `m` enters only through the scalar phase `Phase066 (m * a q)`. -/
theorem contDiff_xi084 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℤ) (a : F → ℝ) (g : F → Fin 24 → ℂ)
    (ha : ContDiff ℝ (∞ : WithTop ℕ∞) a) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => Xi084 m (a q) (g q)) := by
  have hgi : ∀ i : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => g q i) :=
    fun i => contDiff_pi.mp hg i
  have hJ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => KWPole066.Jc066 (g q)) :=
    KWPole066.Jc066.contDiff.comp hg
  have hJJ : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => KWPole066.Jc066 (KWPole066.Jc066 (g q))) :=
    KWPole066.Jc066.contDiff.comp hJ
  have hJi : ∀ i : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => KWPole066.Jc066 (g q) i) :=
    fun i => contDiff_pi.mp hJ i
  have hJJi : ∀ i : Fin 24,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => KWPole066.Jc066 (KWPole066.Jc066 (g q)) i) :=
    fun i => contDiff_pi.mp hJJ i
  have hsin : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => ((Real.sin (a q) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp ha)
  have hcos : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => ((1 - Real.cos (a q) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (Real.contDiff_cos.comp ha))
  have hma : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => (m : ℝ) * a q) := contDiff_const.mul ha
  have hphase : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q => KWPole066.Phase066 ((m : ℝ) * a q)) := by
    have hmul : ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun q => (((m : ℝ) * a q : ℝ) : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp hma).mul contDiff_const
    simpa [KWPole066.Phase066] using Complex.contDiff_exp.comp hmul
  have hfin : (fun q => Xi084 m (a q) (g q))
      = fun q => fun i => (g q i + (Real.sin (a q) : ℂ) * KWPole066.Jc066 (g q) i
          + ((1 - Real.cos (a q) : ℝ) : ℂ) * KWPole066.Jc066 (KWPole066.Jc066 (g q)) i)
            * KWPole066.Phase066 ((m : ℝ) * a q) := by
    funext q
    funext i
    show KWPole066.Uc066 (a q) (g q) i * KWPole066.Phase066 ((m : ℝ) * a q) = _
    rw [KWJoint082.Uc066_jc082]
  rw [hfin]
  refine contDiff_pi.mpr (fun i => ?_)
  exact (((hgi i).add (hsin.mul (hJi i))).add (hcos.mul (hJJi i))).mul hphase

/-- Joint smoothness of the whole integrand of the frozen integer-winding average. -/
theorem contDiff_joint084 (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q : ℝ × SpatialPoint => Xi084 m (-q.1) (F (rot070 q.1 q.2))) :=
  contDiff_xi084 m (fun q : ℝ × SpatialPoint => -q.1)
    (fun q : ℝ × SpatialPoint => F (rot070 q.1 q.2))
    contDiff_fst.neg (hF.comp KWJoint082.contDiff_rot082)

/-- **Smoothness of the frozen integer-winding average**, at every integer `m`. -/
theorem contDiff_P084 (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ)
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (P084 m F) :=
  KWSmooth082.contDiff_phiAverage_smul ((2 * Real.pi)⁻¹ : ℝ)
    (fun φ (z : SpatialPoint) => Xi084 m (-φ) (F (rot070 φ z))) (contDiff_joint084 m F hF)

/-! ## 2. The frozen average of a field vanishing on the orbit. -/

/-- The integer-winding action kills the zero vector, at every `m`. -/
theorem xi084_zero_vector (m : ℤ) (a : ℝ) : Xi084 m a (0 : Fin 24 → ℂ) = 0 := by
  funext i
  show KWPole066.Uc066 a (0 : Fin 24 → ℂ) i * KWPole066.Phase066 ((m : ℝ) * a) = 0
  rw [KWJoint082.Uc066_jc082]
  simp

/-- **Vanishing of the frozen average.** -/
theorem P084_eq_zero084 (m : ℤ) (f : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint)
    (h : ∀ φ : ℝ, φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) → f (rot070 φ z) = 0) :
    P084 m f z = 0 := by
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi), Xi084 m (-θ) (f (rot070 θ z)))
      = ∫ _ in (0 : ℝ)..(2 * Real.pi), (0 : Fin 24 → ℂ) := by
    refine intervalIntegral.integral_congr ?_
    intro φ hφ
    show Xi084 m (-φ) (f (rot070 φ z)) = 0
    rw [h φ hφ, xi084_zero_vector]
  simp only [P084]
  rw [hcongr, intervalIntegral.integral_zero, smul_zero]

/-- The frozen average of the complexified input vanishes off the frozen carrier. -/
theorem P084_zero_off084 (m : ℤ) (p : Pair084) (z : SpatialPoint) (hz : z ∉ K084 p) :
    P084 m (complexAt070 p.1 p.2) z = 0 := by
  have hz' : z ∉ KWSupport082.saturate082
      (tsupport (sliceValue p.1) ∪ tsupport (sliceValue p.2)) := hz
  refine P084_eq_zero084 m _ z (fun φ hφ => ?_)
  have hφ' : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    rwa [Set.uIcc_of_le Real.two_pi_pos.le] at hφ
  exact KWSupport082.complexAt_zero082 p.1 p.2 _ (KWSupport082.orbit_notMem082 hz' hφ')

/-! ## 3. C4: the frozen carrier is compact and lives in the open upper half space. -/

/-- **C4a.**  The frozen common carrier is compact. -/
theorem isCompact_K084 (p : Pair084) (h : PairCore084 p) : IsCompact (K084 p) := by
  have h' : SliceCore p.1 ∧ SliceCore p.2 := h
  have hcR : IsCompact (tsupport (sliceValue p.1)) := h'.1.2.1
  have hcI : IsCompact (tsupport (sliceValue p.2)) := h'.2.2.1
  exact KWSupport082.isCompact_saturate082 (hcR.union hcI)

/-- **C4b.**  The frozen common carrier is inside the open upper half space. -/
theorem K084_subset_spatialH (p : Pair084) (h : PairCore084 p) : K084 p ⊆ spatialH := by
  have h' : SliceCore p.1 ∧ SliceCore p.2 := h
  exact KWSupport082.saturate_subset_spatialH082 (Set.union_subset h'.1.2.2 h'.2.2.2)

/-! ## 4. C2 / C3: both projected components are carried by the SAME frozen carrier. -/

/-- **C2.**  The real part of the winding-`m` projected pair is supported in the frozen
carrier `K084 p`, which does not depend on `m`. -/
theorem supportR084 (m : ℤ) (p : Pair084) (h : PairCore084 p) :
    tsupport (sliceValue (pairProj084 m p).1) ⊆ K084 p := by
  have hKc : IsCompact (K084 p) := isCompact_K084 p h
  have hsub : Function.support (sliceValue (pairProj084 m p).1) ⊆ K084 p := by
    intro z hz
    by_contra hnot
    exact hz (KWSupport082.sliceValue_sliceR_zero082 _ z (P084_zero_off084 m p z hnot))
  exact closure_minimal hsub hKc.isClosed

/-- **C3.**  The imaginary part of the winding-`m` projected pair is supported in the same
frozen carrier `K084 p`. -/
theorem supportI084 (m : ℤ) (p : Pair084) (h : PairCore084 p) :
    tsupport (sliceValue (pairProj084 m p).2) ⊆ K084 p := by
  have hKc : IsCompact (K084 p) := isCompact_K084 p h
  have hsub : Function.support (sliceValue (pairProj084 m p).2) ⊆ K084 p := by
    intro z hz
    by_contra hnot
    exact hz (KWSupport082.sliceValue_sliceI_zero082 _ z (P084_zero_off084 m p z hnot))
  exact closure_minimal hsub hKc.isClosed

/-! ## 5. C1: the winding-`m` projected pair is an actual core pair. -/

/-- **C1.**  At EVERY integer winding index `m`, the projection of an actual core pair is an
actual core pair: both components are globally `C^∞`, compactly supported, and supported
inside `spatialH`.  Unconditional: the only hypothesis is that the input pair is a core pair. -/
theorem pairProj_core084 (m : ℤ) (p : Pair084) (h : PairCore084 p) :
    PairCore084 (pairProj084 m p) := by
  have h' : SliceCore p.1 ∧ SliceCore p.2 := h
  have hF : ContDiff ℝ (∞ : WithTop ℕ∞) (complexAt070 p.1 p.2) :=
    contDiff_complexAt070 p.1 p.2 h'.1 h'.2
  have hP : ContDiff ℝ (∞ : WithTop ℕ∞) (P084 m (complexAt070 p.1 p.2)) :=
    contDiff_P084 m _ hF
  have hKc : IsCompact (K084 p) := isCompact_K084 p h
  have hR : tsupport (sliceValue (pairProj084 m p).1) ⊆ K084 p := supportR084 m p h
  have hI : tsupport (sliceValue (pairProj084 m p).2) ⊆ K084 p := supportI084 m p h
  have hH : K084 p ⊆ spatialH := K084_subset_spatialH p h
  have hcoreR : SliceCore (pairProj084 m p).1 :=
    ⟨KWProjectionConsumer082.contDiff_sliceValue_sliceR082 _ hP,
     hKc.of_isClosed_subset isClosed_closure hR, hR.trans hH⟩
  have hcoreI : SliceCore (pairProj084 m p).2 :=
    ⟨KWProjectionConsumer082.contDiff_sliceValue_sliceI082 _ hP,
     hKc.of_isClosed_subset isClosed_closure hI, hI.trans hH⟩
  exact ⟨hcoreR, hcoreI⟩

end KWCore084

#print axioms KWCore084.contDiff_xi084
#print axioms KWCore084.contDiff_P084
#print axioms KWCore084.isCompact_K084
#print axioms KWCore084.K084_subset_spatialH
#print axioms KWCore084.supportR084
#print axioms KWCore084.supportI084
#print axioms KWCore084.pairProj_core084
