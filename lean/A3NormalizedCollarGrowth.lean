import A3HolderCollar
import A3GaugeActualFirstJets

/-! Return from the actual normalized field to the original physical
correction, on arbitrary compact ordinary sets. The matrix action is
bounded in the actual coefficient norm; no false sup-norm isometry is used. -/
set_option autoImplicit false
noncomputable section
namespace KWA3NormalizedCollarGrowth
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA3RotationPhysical KWA3RotationAction KWA3GaugeActualFirstJets
open KWA3GaugeRotation KWA4NahmRotation KWA4FrameExtraction
open KWA3GrowthCalculus KWA3GrowthPullback KWA3OrdinaryTraceRate
open KWA3HolderSpace KWA3HolderCollar Set
open scoped ContDiff
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

theorem normalized_value (d : Data) (s : Amplitude) (v : Correction) (p : Point) :
    correctionValue (normalizeCorrection d s v) p =
      rotateState (physicalRotation d s (boundaryPoint p)).transpose (correctionValue v p) := by
  rfl

theorem recover_value (d : Data) (s : Amplitude)
    (horth : ∀q : BoundaryPoint, (frameMatrix3 d s q).transpose * frameMatrix3 d s q=1)
    (v : Correction) (p : Point) (hp : boundaryPoint p∈physicalOrdinary d s) :
    rotateState (physicalRotation d s (boundaryPoint p))
      (correctionValue (normalizeCorrection d s v) p)=correctionValue v p := by
  rw [normalized_value]
  have h := nahmRotation_orthogonal d s _ hp (horth _)
  have hh : (physicalRotation d s (boundaryPoint p)).transpose.transpose *
      (physicalRotation d s (boundaryPoint p)).transpose=1 := by
    simpa only [Matrix.transpose_transpose] using Matrix.mul_eq_one_comm.mp h
  simpa only [Matrix.transpose_transpose] using
    rotateState_inverse (physicalRotation d s (boundaryPoint p)).transpose hh (correctionValue v p)

theorem growth_of_normalized (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s))
    (horth : ∀q : BoundaryPoint, (frameMatrix3 d s q).transpose * frameMatrix3 d s q=1)
    (K : Set BoundaryPoint) (hK : IsCompact K) (hKU : K⊆physicalOrdinary d s)
    (v : Correction) (a : ℝ)
    (hv : HasCollarGrowth K a (correctionValue (normalizeCorrection d s v))) :
    HasCollarGrowth K a (correctionValue v) := by
  have hc := boundedStateAction.continuous.comp_continuousOn
    (physical_rotation_smooth d s hg hQ).continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hKU)
  obtain ⟨C,hC,eta,heta,he1,hv⟩ := hv
  refine ⟨max 0 B*C,mul_nonneg (le_max_left _ _) hC,eta,heta,he1,?_⟩
  intro q hq y hy hye
  have hb : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  have hr := recover_value d s horth v (extendPoint q y) (by simpa only [hb] using hKU hq)
  have hm := (boundedStateAction (physicalRotation d s q)).le_opNorm
    (correctionValue (normalizeCorrection d s v) (extendPoint q y))
  rw [boundedStateAction_apply] at hm
  calc
    _ = ‖rotateState (physicalRotation d s q)
      (correctionValue (normalizeCorrection d s v) (extendPoint q y))‖ := by
        simpa only [hb] using (congrArg norm hr).symm
    _ ≤ ‖boundedStateAction (physicalRotation d s q)‖ *
      ‖correctionValue (normalizeCorrection d s v) (extendPoint q y)‖ := hm
    _ ≤ max 0 B*(C*y^a) := mul_le_mul ((hB q hq).trans (le_max_right _ _))
      (hv q hq y hy hye) (norm_nonneg _) (le_max_left _ _)
    _ = _ := by ring

/-- An arbitrary physical patch may have holes. Only its compactness and
ordinary membership are used in recovering the original field's growth. -/
theorem small_normalized_patches_trace (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀v : Correction,∀gamma : ℝ,
      (∀K : Set BoundaryPoint,IsCompact K → K⊆physicalOrdinary d s →
        ∃Ω : Set Point,HeightPatch Ω ∧
          WeightedHolderOn Ω (1/2) gamma (correctionValue (normalizeCorrection d s v)) ∧
          ∃eta : ℝ,0<eta ∧ eta≤1 ∧
            ∀q∈K,∀y : ℝ,0<y → y<eta → extendPoint q y∈Ω) →
      OrdinaryHalfPowerControl d s v := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs v gamma hp
  have hgs := hg s hs
  apply half_growth_trace d s hgs.1 v
  intro K hK hKo
  have hpsi : Continuous (psi d s) := by
    have h := KWA3RotationPhysical.boundaryPoint_smooth.continuous.comp
      (hgs.1.2.2.1.continuous.comp KWA3RotationPhysical.extend_zero_smooth.continuous)
    convert h using 1
    ext q i
    fin_cases i <;> rfl
  have himage : psi d s '' K⊆physicalOrdinary d s := by
    rintro q ⟨z,hz,rfl⟩
    change inverseBoundary d s (psi d s z)∈ordinaryBoundary d
    rw [inverseBoundary_psi d s hgs.1]
    exact hKo hz
  obtain ⟨Ω,hΩ,hv,hcover⟩ := hp (psi d s '' K) (hK.image hpsi) himage
  exact growth_of_normalized d s hgs.1 hgs.2.1 (fun q => (hgs.2.2 q).1)
    _ (hK.image hpsi) himage v (1/2) (weightedHolder_collar hΩ hv hcover)

end KWA3NormalizedCollarGrowth
