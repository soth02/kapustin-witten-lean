import SourceChecks717

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialBind718
open KWKerRealSourceBindCore717 Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

/-- Signed permutation of the eight factors, acting identically on su(2).
The factor order is Taubes I.1.5, p5; the matrices below are read from I.1.6.
C1-BRIDGE row RadialFactorization. -/
noncomputable def signedFactors (s : Fin 8 → ℝ) (k : Fin 8 → Fin 8) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (EuclideanSpace.equiv (Fin 8 × Fin 3) ℝ).symm
      (fun r => s r.1 * v (k r.1, r.2))
    map_add' := by intros; ext r; simp [mul_add]
    map_smul' := by intros; ext r; simp [mul_left_comm] }

@[simp] theorem signedFactors_apply (s : Fin 8 → ℝ) (k : Fin 8 → Fin 8)
    (v : V) (r : Fin 8 × Fin 3) : signedFactors s k v r = s r.1 * v (k r.1, r.2) := rfl

/-- Coefficient of nabla_1 in the literal matrix I.1.6, Taubes p5.
C1-BRIDGE row RadialFactorization (right-U frame). -/
noncomputable def gamma1 : V →L[ℝ] V :=
  signedFactors ![-1,1,-1,1,-1,1,-1,1] ![3,6,5,0,7,2,1,4]
/-- Coefficient of nabla_2 in I.1.6, Taubes p5; same bridge row. -/
noncomputable def gamma2 : V →L[ℝ] V :=
  signedFactors ![-1,-1,1,1,-1,-1,1,1] ![6,3,4,1,2,7,0,5]
/-- Coefficient of [a_1,.] in I.1.6, Taubes p5; same bridge row. -/
noncomputable def rho1 : V →L[ℝ] V :=
  signedFactors ![1,1,-1,1,-1,-1,1,-1] ![7,2,1,4,3,6,5,0]
/-- Coefficient of [a_2,.] in I.1.6, Taubes p5; same bridge row. -/
noncomputable def rho2 : V →L[ℝ] V :=
  signedFactors ![-1,1,1,1,1,-1,-1,-1] ![2,7,0,5,6,3,4,1]
/-- Coefficient of [a_3,.] in I.1.6, Taubes p5; same bridge row. -/
noncomputable def rho3 : V →L[ℝ] V :=
  signedFactors ![1,-1,1,1,-1,1,-1,-1] ![1,0,7,6,5,4,3,2]

theorem gamma1_sq (v : V) : gamma1 (gamma1 v) = -v := by
  ext ⟨r,j⟩; fin_cases r <;> simp [gamma1]
theorem gamma2_sq (v : V) : gamma2 (gamma2 v) = -v := by
  ext ⟨r,j⟩; fin_cases r <;> simp [gamma2]
theorem gamma_anticommute (v : V) : gamma1 (gamma2 v) = -gamma2 (gamma1 v) := by
  ext ⟨r,j⟩; fin_cases r <;> simp [gamma1, gamma2]

/-- Homogeneous frame numerator, U=(t+z1 gamma1+z2 gamma2)/R.
At R=1 it is U for e=1 and its transpose for e=-1. Taubes p24 II.4.4;
C1-BRIDGE row RadialFactorization. No conjugation of W is performed. -/
noncomputable def frame (e : ℝ) (q : Space) (v : V) : V :=
  q 2 • v + (e * q 0) • gamma1 v + (e * q 1) • gamma2 v

theorem frame_zero (e : ℝ) (q : Space) : frame e q 0 = 0 := by simp [frame]

theorem frame_inverse_numerator (q : Space) (v : V) :
    frame (-1) q (frame 1 q v) = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) • v := by
  ext ⟨r,j⟩; fin_cases r <;> simp [frame, gamma1, gamma2] <;> ring

theorem frame_inverse_numerator' (q : Space) (v : V) :
    frame 1 q (frame (-1) q v) = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) • v := by
  ext ⟨r,j⟩; fin_cases r <;> simp [frame, gamma1, gamma2] <;> ring

theorem sphere_squares (p : Sphere) : p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 := by
  have h := modelQ_on_sphere p
  dsimp [modelQ, Q2, tau] at h
  nlinarith

/-- Literal angular U and its inverse, Taubes p24, same bridge row. -/
noncomputable def U (p : Sphere) (v : V) : V := frame 1 p.val v
noncomputable def Uinv (p : Sphere) (v : V) : V := frame (-1) p.val v

theorem Uinv_U (p : Sphere) (v : V) : Uinv p (U p v) = v := by
  rw [Uinv, U, frame_inverse_numerator, sphere_squares, one_smul]
theorem U_Uinv (p : Sphere) (v : V) : U p (Uinv p v) = v := by
  rw [Uinv, U, frame_inverse_numerator', sphere_squares, one_smul]

theorem frame_smooth (e : ℝ) {F : Space → V} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q => frame e q (F q)) := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space => q i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  exact ((hc 2).smul hF).add
    (((contDiff_const.mul (hc 0)).smul (gamma1.contDiff.comp hF))) |>.add
    ((contDiff_const.mul (hc 1)).smul (gamma2.contDiff.comp hF))

/-- The same frame on the represented 717 core, with smoothness and compact
support proved, not assumed. Taubes p24; C1-BRIDGE RadialFactorization. -/
noncomputable def frameCore (e : ℝ) (xi : Core) : Core :=
  ⟨fun p => frame e p.val (xi.val p), by
    refine ⟨⟨fun q => frame e q (ambientExtension xi q),
      frame_smooth e (ambientExtension_smooth xi), ?_⟩,
      HasCompactSupport.of_compactSpace _, ?_⟩
    · intro p; simp only [ambientExtension_restrict]
    · apply Set.Subset.trans (closure_minimal ?_ (isClosed_tsupport xi.val)) xi.property.2.2
      intro p hp
      apply subset_closure
      intro hz
      exact hp (by simp only [hz, frame_zero])⟩

noncomputable def UCore : Core → Core := frameCore 1
noncomputable def UinvCore : Core → Core := frameCore (-1)

theorem UCore_inverse (xi : Core) : UinvCore (UCore xi) = xi := by
  apply Subtype.ext; funext p; exact Uinv_U p (xi.val p)
theorem UinvCore_inverse (xi : Core) : UCore (UinvCore xi) = xi := by
  apply Subtype.ext; funext p; exact U_Uinv p (xi.val p)

theorem U_north (v : V) : U north v = v := by simp [U, frame, north, northVec]
theorem Uinv_north (v : V) : Uinv north v = v := by simp [Uinv, frame, north, northVec]
theorem U_witness_nonzero : (UCore coreWitness).val north ≠ 0 := by
  change U north (coreWitness.val north) ≠ 0
  rw [U_north, coreWitness_at_north]; exact fibreWitness_ne

theorem U_equator (v : V) : U equator v = gamma1 v := by
  simp [U, frame, equator, equatorVec, show (2 : Fin 3) ≠ 0 by decide]
theorem U_equator_witness_nonzero : U equator fibreWitness ≠ 0 := by
  rw [U_equator]
  intro h
  have h' := congrArg (fun v : V => v (3,2)) h
  change (1 : ℝ) * 1 = 0 at h'
  norm_num at h'

/-- A sign mutation is detected at the equator, which is a frame point but is
not a point of Splus. This is not a claim of a core section with boundary trace. -/
theorem wrong_U_sign : U equator fibreWitness ≠ Uinv equator fibreWitness := by
  intro h
  have h' := congrArg (fun v : V => v (3,2)) h
  norm_num [U, Uinv, frame, equator, equatorVec] at h'
  change (1 : ℝ) * 1 = -(1 * 1) at h'
  norm_num at h'

end KWKerRealRadialBind718
