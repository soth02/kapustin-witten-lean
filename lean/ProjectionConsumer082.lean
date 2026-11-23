/-
Packet 082 parent consumer.

Everything here is proved against the frozen `ProjectionData082` text.  Three groups:

  * `§1` UNCONDITIONAL facts about the literal average: the unpacking round trip
    `complexAt_projected082`, the fixed-radius RETRACTION `projected_retract082` (which needs
    only the input mode law at that one radius, not global smoothness or support), and the
    accepted-080 nonzero sample `projected_witness082`.
  * `§2` the covariance -> every-positive-radius mode law step `projected_mode082_of_covariance`.
  * `§3` the physical join `conditional_projected_physical_nonneg082`, which consumes the
    actual `KWPhysical079.physical_profile_energy079` identity and the actual
    `KWActualModeOne070.actual_mode_one_improper_energy070` sign on the PROJECTED pair.

No `sorry`, no custom axiom.  Hypotheses that lanes A/B/C are to discharge appear as explicit
binders; nothing in this file assumes a conclusion of the packet.
-/
import ProjectionData082
import ActualModeOne070
import PhysicalProfile079
import NonzeroModeOne080
import ProjectionSupport082
import ProjectionAverage082
import SmoothProjector082
import JointSmooth082

set_option autoImplicit false

noncomputable section

namespace KWProjectionConsumer082

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open KWProjection082
open scoped ContDiff

/-! ## 1. Unconditional facts about the literal average. -/

/-- **The projected complexified trace IS the average.**  Pure unpacking round trip; no
property of the average is used. -/
theorem complexAt_projected082 (vR vI : SliceCorrection) (z : SpatialPoint) :
    complexAt070 (projectedR082 vR vI) (projectedI082 vR vI) z
      = P082 (complexAt070 vR vI) z :=
  KWProjectionConsumer081.complexAt_unpack081 (P082 (complexAt070 vR vI)) z

theorem X070_projected082 (vR vI : SliceCorrection) (r : ℝ) (n : SpatialPoint) :
    X070 (projectedR082 vR vI) (projectedI082 vR vI) r n
      = P082 (complexAt070 vR vI) (fun i => r * n i) :=
  complexAt_projected082 vR vI (fun i => r * n i)

theorem two_pi_ne_zero082 : (2 * Real.pi) ≠ 0 :=
  ne_of_gt (by positivity)

/-- **The fixed-radius retraction.**  If the INPUT pair already obeys the mode law at the
single radius `r`, the average returns the input trace at every upper unit-sphere direction.
Only `ModeOneTrace070 vR vI r` at that one radius is assumed: no smoothness, support,
integrability or global mode hypothesis. -/
theorem projected_retract082 (vR vI : SliceCorrection) (r : ℝ)
    (hm : ModeOneTrace070 vR vI r)
    (n : SpatialPoint) (hn : (∑ i, n i ^ 2) = 1) (hpos : 0 < n 2) :
    X070 (projectedR082 vR vI) (projectedI082 vR vI) r n = X070 vR vI r n := by
  have hx : ∀ φ : ℝ,
      KWPole066.Xi066 (-φ) (complexAt070 vR vI (rot070 φ (fun i => r * n i)))
        = X070 vR vI r n := by
    intro φ
    have hrot : rot070 φ (fun i => r * n i) = (fun i => r * rot070 φ n i) :=
      (KWProjectionConsumer081.rot070_smul081 r φ n).symm
    rw [hrot]
    have hstep : X070 vR vI r (rot070 φ n) = KWPole066.Xi066 φ (X070 vR vI r n) :=
      hm n hn hpos φ
    show KWPole066.Xi066 (-φ) (X070 vR vI r (rot070 φ n)) = X070 vR vI r n
    rw [hstep, KWProjectionConsumer081.xi_inverse081]
  rw [X070_projected082, P082]
  have hcongr :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          KWPole066.Xi066 (-φ) (complexAt070 vR vI (rot070 φ (fun i => r * n i))))
        = ∫ _φ in (0 : ℝ)..(2 * Real.pi), X070 vR vI r n :=
    intervalIntegral.integral_congr (fun φ _ => hx φ)
  rw [hcongr, intervalIntegral.integral_const, smul_smul]
  rw [sub_zero, inv_mul_cancel₀ two_pi_ne_zero082, one_smul]

/-! ## 2. Covariance transports to the every-positive-radius mode law. -/

/-- **Covariance ⇒ mode law at every radius.**  The only hypothesis is the all-point
covariance of the literal average, which lane C supplies for continuous inputs.  Note the
conclusion holds at every real `r`, in particular at every `r > 0`, and the upper pole is
inside the quantified domain exactly as in `ModeOneTrace070`. -/
theorem projected_mode082_of_covariance (vR vI : SliceCorrection)
    (hcov : ∀ (z : SpatialPoint) (θ : ℝ),
      P082 (complexAt070 vR vI) (rot070 θ z)
        = KWPole066.Xi066 θ (P082 (complexAt070 vR vI) z))
    (r : ℝ) :
    ModeOneTrace070 (projectedR082 vR vI) (projectedI082 vR vI) r := by
  intro n _hn _hpos φ
  rw [X070_projected082, X070_projected082]
  rw [KWProjectionConsumer081.rot070_smul081 r φ n]
  exact hcov (fun i => r * n i) φ

/-! ## 3. The actual physical join. -/

/-- **The projected physical energy sign.**  Given the two constructed core proofs for the
projected pair and its mode law at the physical radius `r`, the sum of the two literal
physical `Q` energies at the projected core points is nonnegative.  The proof is the accepted
079 physical/profile identity followed by the accepted 070 improper-energy sign; no sign,
admission, integrability or normalisation premise survives. -/
theorem conditional_projected_physical_nonneg082 (vR vI : SliceCorrection) (r : ℝ) (hr : 0 < r)
    (hpR : SliceCore (projectedR082 vR vI)) (hpI : SliceCore (projectedI082 vR vI))
    (hm : ModeOneTrace070 (projectedR082 vR vI) (projectedI082 vR vI) r) :
    0 ≤ KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hpR hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hpI hr) := by
  have hid := KWPhysical079.physical_profile_energy079
    (projectedR082 vR vI) (projectedI082 vR vI) hpR hpI r hr hm
  have hq := (KWActualModeOne070.actual_mode_one_improper_energy070
    (projectedR082 vR vI) (projectedI082 vR vI) hpR hpI r hr hm).2.1
  rw [hid]
  have h2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  exact mul_nonneg h2 hq

/-- The useful explicit intermediate: the projected physical/profile identity itself. -/
theorem projected_physical_identity082 (vR vI : SliceCorrection) (r : ℝ) (hr : 0 < r)
    (hpR : SliceCore (projectedR082 vR vI)) (hpI : SliceCore (projectedI082 vR vI))
    (hm : ModeOneTrace070 (projectedR082 vR vI) (projectedI082 vR vI) r) :
    KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hpR hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hpI hr)
      = (2 * Real.pi) * KWGlobal067.Q067
          (traceProfile070 (projectedR082 vR vI) (projectedI082 vR vI) r) :=
  KWPhysical079.physical_profile_energy079
    (projectedR082 vR vI) (projectedI082 vR vI) hpR hpI r hr hm

/-! ## 4. The accepted-080 nonzero sample survives the projection. -/

theorem meridian_unit082 :
    (∑ i, meridian070 (3 / 5 : ℝ) i ^ 2) = 1 ∧ 0 < meridian070 (3 / 5 : ℝ) 2 := by
  have hs : KWCompact061.sCurve061 (3 / 5 : ℝ) = 4 / 5 := by
    have h : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
    rw [KWCompact061.sCurve061, h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_three]
    simp only [meridian070_zero, meridian070_one, meridian070_two, hs]
    norm_num
  · rw [meridian070_two]; norm_num

/-- **The projected nonzero witness.**  The projection of the accepted 080 pair still has
slot-3 meridian value `4/5` at height `3/5` and radius one.  Obtained from the retraction,
not from a new witness construction: with the normalisation removed the same computation
would give `8π/5`, and with the whole-`Xi` sign flipped it would give `0`. -/
theorem projected_witness082 :
    traceProfile070 (projectedR082 KWNonzero080.wR080 KWNonzero080.wI080)
        (projectedI082 KWNonzero080.wR080 KWNonzero080.wI080) (1 : ℝ) (3 / 5) (3 : Fin 24)
      = (4 / 5 : ℂ) := by
  have hret := projected_retract082 KWNonzero080.wR080 KWNonzero080.wI080 (1 : ℝ)
    KWNonzero080.modeOne_wR_wI080 (meridian070 (3 / 5 : ℝ))
    meridian_unit082.1 meridian_unit082.2
  have h3 := congrFun hret (3 : Fin 24)
  rw [traceProfile070]
  rw [h3]
  exact KWNonzero080.traceProfile_value080


/-! ## 5. The conditional package.

`projected_core082_of_regularity` is the literal `SliceCore` repackaging: it consumes exactly
the six regularity facts that lanes A (smoothness) and B (compact support in positive height)
are to supply for the projected pair, and produces the two `SliceCore` proofs the physical
consumer needs.  `projection_package082` then chains everything in this file.  Every premise
below is a lane obligation, not a packet conclusion. -/

theorem projected_core082_of_regularity (vR vI : SliceCorrection)
    (hsmoothR : ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (projectedR082 vR vI)))
    (hsuppR : HasCompactSupport (sliceValue (projectedR082 vR vI)))
    (htsR : tsupport (sliceValue (projectedR082 vR vI)) ⊆ spatialH)
    (hsmoothI : ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (projectedI082 vR vI)))
    (hsuppI : HasCompactSupport (sliceValue (projectedI082 vR vI)))
    (htsI : tsupport (sliceValue (projectedI082 vR vI)) ⊆ spatialH) :
    SliceCore (projectedR082 vR vI) ∧ SliceCore (projectedI082 vR vI) :=
  ⟨⟨hsmoothR, hsuppR, htsR⟩, ⟨hsmoothI, hsuppI, htsI⟩⟩

/-- **The assembled conditional consumer.**  From the projected-pair core proofs and the
all-point covariance of the literal average, every clause the packet's primary event needs is
available at every positive radius: the mode law, the physical/profile identity, the physical
energy sign, and — at any radius where the INPUT already obeys the mode law — the retraction.
The two premises `hcore` and `hcov` are precisely the lane obligations. -/
theorem projection_package082 (vR vI : SliceCorrection)
    (hcore : SliceCore (projectedR082 vR vI) ∧ SliceCore (projectedI082 vR vI))
    (hcov : ∀ (z : SpatialPoint) (θ : ℝ),
      P082 (complexAt070 vR vI) (rot070 θ z)
        = KWPole066.Xi066 θ (P082 (complexAt070 vR vI) z))
    (r : ℝ) (hr : 0 < r) :
    ModeOneTrace070 (projectedR082 vR vI) (projectedI082 vR vI) r ∧
    KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hcore.1 hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hcore.2 hr)
      = (2 * Real.pi) * KWGlobal067.Q067
          (traceProfile070 (projectedR082 vR vI) (projectedI082 vR vI) r) ∧
    0 ≤ KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hcore.1 hr)
      + KWAngularCoreEnergy.Q (KWAngularClosedGraph.corePoint hcore.2 hr) := by
  have hm : ModeOneTrace070 (projectedR082 vR vI) (projectedI082 vR vI) r :=
    projected_mode082_of_covariance vR vI hcov r
  exact ⟨hm,
    projected_physical_identity082 vR vI r hr hcore.1 hcore.2 hm,
    conditional_projected_physical_nonneg082 vR vI r hr hcore.1 hcore.2 hm⟩


/-- **Core from smoothness alone.**  Lane B's compact-support-in-positive-height theorems are
consumed here, so the only remaining `SliceCore` obligation for the projected pair is the
`ContDiff` clause. -/
theorem projected_core082_of_smooth (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI)
    (hsmoothR : ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (projectedR082 vR vI)))
    (hsmoothI : ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (projectedI082 vR vI))) :
    SliceCore (projectedR082 vR vI) ∧ SliceCore (projectedI082 vR vI) :=
  ⟨⟨hsmoothR, (KWSupport082.projectedR_support082 vR vI hR hI).1,
      (KWSupport082.projectedR_support082 vR vI hR hI).2⟩,
   ⟨hsmoothI, (KWSupport082.projectedI_support082 vR vI hR hI).1,
      (KWSupport082.projectedI_support082 vR vI hR hI).2⟩⟩


/-! ## 6. Lane integration.

Lane B (`KWSupport082`), lane C (`KWAverage082`) and lane A (`KWSmooth082`) are consumed here
on the ACTUAL objects.  Continuity of the complexified input trace, which lane C left as an
explicit binder, is discharged from the accepted `contDiff_complexAt070`. -/

theorem continuous_complexAt082 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI) :
    Continuous (complexAt070 vR vI) :=
  (contDiff_complexAt070 vR vI hR hI).continuous

/-- **Orbit integrability at every spatial point**, on the actual input. -/
theorem integrable_orbit082 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (z : SpatialPoint) :
    IntervalIntegrable
      (fun φ => KWPole066.Xi066 (-φ) (complexAt070 vR vI (rot070 φ z)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  KWAverage082.orbit_integrable082 (complexAt070 vR vI)
    (continuous_complexAt082 vR vI hR hI) z

/-- **All-point covariance of the literal average**, on the actual input. -/
theorem projected_covariance082 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (z : SpatialPoint) (θ : ℝ) :
    P082 (complexAt070 vR vI) (rot070 θ z)
      = KWPole066.Xi066 θ (P082 (complexAt070 vR vI) z) :=
  KWAverage082.covariance082 (complexAt070 vR vI)
    (continuous_complexAt082 vR vI hR hI) z θ

/-- **The mode law at every positive radius**, with no remaining premise beyond the two input
core proofs.  The upper pole is inside the quantified domain of `ModeOneTrace070`. -/
theorem projected_mode082 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) :
    ModeOneTrace070 (projectedR082 vR vI) (projectedI082 vR vI) r :=
  projected_mode082_of_covariance vR vI
    (KWAverage082.covariance_all082 (complexAt070 vR vI)
      (continuous_complexAt082 vR vI hR hI)) r

/-- **Global idempotence of the average** on the actual input. -/
theorem projected_idempotent082 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI) :
    P082 (P082 (complexAt070 vR vI)) = P082 (complexAt070 vR vI) :=
  KWAverage082.idempotent082 (complexAt070 vR vI) (continuous_complexAt082 vR vI hR hI)

/-! ### Smoothness of the projected slice values from smoothness of the average. -/

theorem contDiff_sliceValue_sliceR082 (G : SpatialPoint → Fin 24 → ℂ)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (KWProjectionConsumer081.sliceR081 G)) := by
  have hcomp : ∀ j : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => G z j) :=
    fun j => contDiff_pi.mp hG j
  have h : sliceValue (KWProjectionConsumer081.sliceR081 G)
      = fun z : SpatialPoint => KWProjectionConsumer081.unpackR081 (G z) := rfl
  rw [h]
  refine ContDiff.prodMk ?_ ?_ <;>
    refine contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun k => ?_))
  · exact Complex.reCLM.contDiff.comp (hcomp (slotIdx070 (0, i, k)))
  · exact Complex.reCLM.contDiff.comp (hcomp (slotIdx070 (1, i, k)))

theorem contDiff_sliceValue_sliceI082 (G : SpatialPoint → Fin 24 → ℂ)
    (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (KWProjectionConsumer081.sliceI081 G)) := by
  have hcomp : ∀ j : Fin 24, ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => G z j) :=
    fun j => contDiff_pi.mp hG j
  have h : sliceValue (KWProjectionConsumer081.sliceI081 G)
      = fun z : SpatialPoint => KWProjectionConsumer081.unpackI081 (G z) := rfl
  rw [h]
  refine ContDiff.prodMk ?_ ?_ <;>
    refine contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun k => ?_))
  · exact Complex.imCLM.contDiff.comp (hcomp (slotIdx070 (0, i, k)))
  · exact Complex.imCLM.contDiff.comp (hcomp (slotIdx070 (1, i, k)))

/-- **The projected pair is a core pair, given joint smoothness of the phased orbit map.**
The single remaining premise `hjoint` is the joint `C^∞` regularity of
`(φ, z) ↦ Xi066 (-φ) (complexAt070 vR vI (rot070 φ z))`; lane A's `contDiff_P082` converts it
into smoothness of the average, lane B supplies compact support in positive height, and the
three clauses of `SliceCore` are assembled here. -/
theorem projected_core082_of_joint (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI)
    (hjoint : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × SpatialPoint =>
        KWPole066.Xi066 (-p.1) (complexAt070 vR vI (rot070 p.1 p.2)))) :
    SliceCore (projectedR082 vR vI) ∧ SliceCore (projectedI082 vR vI) := by
  have hP : ContDiff ℝ (∞ : WithTop ℕ∞) (P082 (complexAt070 vR vI)) :=
    KWSmooth082.contDiff_P082 (complexAt070 vR vI) hjoint
  exact projected_core082_of_smooth vR vI hR hI
    (contDiff_sliceValue_sliceR082 _ hP) (contDiff_sliceValue_sliceI082 _ hP)

/-- **The packet consumer, conditional only on `hjoint`.** -/
theorem projected_physical_nonneg082_of_joint (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI)
    (hjoint : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p : ℝ × SpatialPoint =>
        KWPole066.Xi066 (-p.1) (complexAt070 vR vI (rot070 p.1 p.2))))
    (r : ℝ) (hr : 0 < r) :
    0 ≤ KWAngularCoreEnergy.Q
          (KWAngularClosedGraph.corePoint (projected_core082_of_joint vR vI hR hI hjoint).1 hr)
      + KWAngularCoreEnergy.Q
          (KWAngularClosedGraph.corePoint (projected_core082_of_joint vR vI hR hI hjoint).2 hr) :=
  conditional_projected_physical_nonneg082 vR vI r hr
    (projected_core082_of_joint vR vI hR hI hjoint).1
    (projected_core082_of_joint vR vI hR hI hjoint).2
    (projected_mode082 vR vI hR hI r)


/-! ## 7. The unconditional consumer.

`KWJoint082.contDiff_joint082` discharges the last premise, so the two projected corrections
are literal `SliceCore` objects and the physical energy sign holds outright. -/

/-- **Clause 1 of the packet target.**  The projected pair consists of actual core slice
corrections: globally `C^∞`, compactly supported, support inside `{z | 0 < z 2}`. -/
theorem projected_core082 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI) :
    SliceCore (projectedR082 vR vI) ∧ SliceCore (projectedI082 vR vI) :=
  projected_core082_of_joint vR vI hR hI (KWJoint082.contDiff_joint082 vR vI hR hI)

/-- **Clause 4 of the packet target.**  The projected actual physical angular energy sum is
nonnegative at every positive physical radius, for every original core pair. -/
theorem projected_physical_nonneg082 (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI) (r : ℝ) (hr : 0 < r) :
    0 ≤ KWAngularCoreEnergy.Q
          (KWAngularClosedGraph.corePoint (projected_core082 vR vI hR hI).1 hr)
      + KWAngularCoreEnergy.Q
          (KWAngularClosedGraph.corePoint (projected_core082 vR vI hR hI).2 hr) :=
  conditional_projected_physical_nonneg082 vR vI r hr
    (projected_core082 vR vI hR hI).1 (projected_core082 vR vI hR hI).2
    (projected_mode082 vR vI hR hI r)

/-- The physical/profile identity at the projected pair, unconditional. -/
theorem projected_physical_identity_final082 (vR vI : SliceCorrection)
    (hR : SliceCore vR) (hI : SliceCore vI) (r : ℝ) (hr : 0 < r) :
    KWAngularCoreEnergy.Q
          (KWAngularClosedGraph.corePoint (projected_core082 vR vI hR hI).1 hr)
      + KWAngularCoreEnergy.Q
          (KWAngularClosedGraph.corePoint (projected_core082 vR vI hR hI).2 hr)
      = (2 * Real.pi) * KWGlobal067.Q067
          (traceProfile070 (projectedR082 vR vI) (projectedI082 vR vI) r) :=
  projected_physical_identity082 vR vI r hr
    (projected_core082 vR vI hR hI).1 (projected_core082 vR vI hR hI).2
    (projected_mode082 vR vI hR hI r)

end KWProjectionConsumer082
