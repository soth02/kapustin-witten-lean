import AngularOperator718
import FrameMetric718

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialBind718
open KWKerRealSourceBindCore717 Set MeasureTheory Filter Metric
open scoped InnerProductSpace RealInnerProductSpace ContDiff Topology

abbrev Field := Space → V

/-- Source (t,z1,z2)=(y,x,w), with x3-invariance built into the three-variable
carrier. Taubes pp22-24; C1-BRIDGE RadialFactorization. -/
noncomputable def sourceDomain : Set Space := {q | 0 < q 2}

/-- Genuine source tests, extended smoothly by zero to all of Euclidean space.
Compact support INSIDE y>0 excludes both R=0 and the equator. The collar is
section dependent. Taubes p23 x3-invariant tests; C1-BRIDGE RadialFactorization.
This is a carrier definition, not a new hypothesis of T. -/
noncomputable def IsRadialTest (f : Field) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ sourceDomain
abbrev RadialTest := {f : Field // IsRadialTest f}

/-- Actual radial derivative with A_R omitted only by the proved model fact
below. Taubes II.4.4 p24, C1-BRIDGE RadialFactorization. -/
noncomputable def dR2 (f : Field) : Field :=
  fun q => fderiv ℝ f q (‖q‖⁻¹ • q)
/-- Multiplication by 1/R; only y>0 is used for source statements. -/
noncomputable def invR (f : Field) : Field := fun q => ‖q‖⁻¹ • f q
/-- Right-hand U on the spatial source, Taubes p24 II.4.4. -/
noncomputable def U2 (f : Field) : Field := fun q => ‖q‖⁻¹ • frame 1 q (f q)
/-- The transpose frame, used on the INPUT to the angular part. -/
noncomputable def Uinv2 (f : Field) : Field := fun q => ‖q‖⁻¹ • frame (-1) q (f q)

/-- Cartesian source covariant derivative. Taubes p22 II.4.1. -/
noncomputable def nablaCartesian (f : Field) (q : Space) (i : Fin 3) : V :=
  fderiv ℝ f q (sigma i) + diagonalAd (modelConnection q i) (f q)

/-- Xi is independently defined by the literal source Cartesian operator,
not by the desired factorization. Taubes p22 II.4.1; bridge RadialFactorization.
The original-frame model connection/Higgs are exactly 717's objects. -/
noncomputable def Xi2 (f : Field) : Field := fun q =>
  nablaCartesian f q 2 + gamma1 (nablaCartesian f q 0) + gamma2 (nablaCartesian f q 1) +
    rho1 (diagonalAd (modelHiggs q 0) (f q)) +
    rho2 (diagonalAd (modelHiggs q 1) (f q)) +
    rho3 (diagonalAd (modelHiggs q 2) (f q))

/-- Cartesian vectors projected tangentially to the sphere of radius R.
This is not a coordinate chart, so it retains the regular pole. -/
noncomputable def radialTangent (q : Space) (i : Fin 3) : Space :=
  sigma i - (q i / ‖q‖ ^ 2) • q

/-- Tangential covariant derivative before multiplying by R. A_R=0 ensures
that the connection on a projected vector agrees with the Cartesian row.
Taubes II.4.1/4.4; C1-BRIDGE RadialFactorization. -/
noncomputable def nablaRadialTangent (f : Field) (q : Space) (i : Fin 3) : V :=
  fderiv ℝ f q (radialTangent q i) + diagonalAd (modelConnection q i) (f q)

/-- R times the tangential part of Xi, before the right-U change of frame.
The definition contains tangential derivatives, not a subtraction involving
the desired factorization. Taubes p24 II.4.4; same bridge row. -/
noncomputable def angularAtRadius (f : Field) : Field := fun q => ‖q‖ •
  (nablaRadialTangent f q 2 + gamma1 (nablaRadialTangent f q 0) +
    gamma2 (nablaRadialTangent f q 1) +
    rho1 (diagonalAd (modelHiggs q 0) (f q)) +
    rho2 (diagonalAd (modelHiggs q 1) (f q)) +
    rho3 (diagonalAd (modelHiggs q 2) (f q)))

/-- Omega on radial fields, in the right-U frame: tangential part applied to
U^{-1}f. Taubes p24 II.4.4; C1-BRIDGE RadialFactorization.
The zero-radius totalization is not a source boundary value. -/
noncomputable def OmegaRadial2 (f : Field) : Field := angularAtRadius (Uinv2 f)

/-- The radial contraction of the LITERAL source connection is zero,
including all finite ambient rational totalizations. No new premise is used. -/
theorem modelConnection_radial_zero (q : Space) :
    (∑ i : Fin 3, q i • modelConnection q i) = 0 := by
  have h : q 0 * (-q 1 / modelQ q) + q 1 * (q 0 / modelQ q) = 0 := by ring
  simpa [Fin.sum_univ_succ, modelConnection, smul_smul, ← add_smul] using
    congrArg (fun c : ℝ => c • sigma 2) h

noncomputable def radialConnection (q : Space) : Space :=
  ‖q‖⁻¹ • ∑ i : Fin 3, q i • modelConnection q i
theorem radialConnection_zero (q : Space) : radialConnection q = 0 := by
  simp [radialConnection, modelConnection_radial_zero]

noncomputable def nablaR2 (f : Field) : Field :=
  fun q => dR2 f q + diagonalAd (radialConnection q) (f q)

/-- This is the required nabla_R=d_R replacement for the model, proved before
any proposed I-FACTOR binding. Taubes p24; C1-BRIDGE RadialFactorization. -/
theorem nablaR2_eq_dR2 (f : Field) : nablaR2 f = dR2 f := by
  funext q
  simp only [nablaR2, radialConnection_zero]
  have hz : diagonalAd 0 (f q) = 0 := by
    ext ⟨r,j⟩; fin_cases j <;> simp [diagonalAd, taubesBracket]
  rw [hz, add_zero]

/-- An explicit compact radial test around R=1 at the regular pole. -/
noncomputable def radialBump : ContDiffBump northVec :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩
noncomputable def radialWitness (q : Space) : V := radialBump q • fibreWitness

theorem radialWitness_smooth : ContDiff ℝ ∞ radialWitness :=
  radialBump.contDiff.smul contDiff_const

theorem radialWitness_support : tsupport radialWitness ⊆ closedBall northVec (1/2 : ℝ) := by
  apply closure_minimal _ isClosed_closedBall
  intro q hq
  have hb : radialBump q ≠ 0 := by
    intro hz; exact hq (by simp [radialWitness, hz])
  have hm : q ∈ ball northVec radialBump.rOut := radialBump.support_eq ▸ hb
  exact ball_subset_closedBall hm

theorem radialWitness_isTest : IsRadialTest radialWitness := by
  refine ⟨radialWitness_smooth, radialBump.hasCompactSupport.smul_right, ?_⟩
  intro q hq
  have hd : ‖q - northVec‖ ≤ (1/2 : ℝ) := by
    simpa [mem_closedBall, dist_eq_norm] using radialWitness_support hq
  have hc := PiLp.norm_apply_le (q - northVec) (2 : Fin 3)
  have ha : |q 2 - 1| ≤ (1/2 : ℝ) := by
    simpa [northVec, Real.norm_eq_abs] using hc.trans hd
  change 0 < q 2
  have := (abs_le.mp ha).1
  linarith

noncomputable def radialTestWitness : RadialTest := ⟨radialWitness, radialWitness_isTest⟩

theorem radialWitness_at_north : radialWitness northVec = fibreWitness := by
  have h : radialBump northVec = 1 := radialBump.one_of_mem_closedBall (by
    simp [radialBump, mem_closedBall])
  simp [radialWitness, h]

theorem radialWitness_nonzero : radialWitness ≠ 0 := by
  intro h
  have hh := congrFun h northVec
  rw [radialWitness_at_north] at hh
  exact fibreWitness_ne hh

theorem U2_witness_north : U2 radialWitness northVec = fibreWitness := by
  simp [U2, northVec_norm, radialWitness_at_north,
    ← show U north fibreWitness = frame 1 northVec fibreWitness from rfl, U_north]

/-- A known non-member, including the excluded boundary point y=0. -/
theorem constant_not_radialTest : ¬ IsRadialTest (fun _ : Space => fibreWitness) := by
  intro h
  have hs : (0 : Space) ∈ tsupport (fun _ : Space => fibreWitness) :=
    subset_closure fibreWitness_ne
  have hp := h.2.2 hs
  change (0 : ℝ) < 0 at hp
  exact (lt_irrefl 0) hp

theorem source_no_origin : (0 : Space) ∉ sourceDomain := by simp [sourceDomain]
theorem source_no_equator : equatorVec ∉ sourceDomain := by
  simp [sourceDomain, equatorVec, show (2 : Fin 3) ≠ 0 by decide]
theorem source_north : northVec ∈ sourceDomain := by norm_num [sourceDomain, northVec]

end KWKerRealRadialBind718
