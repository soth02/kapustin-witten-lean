import A3LocalizedNormalizedEnergyJet
import A3GaugeActualFirstJets
import A3OrdinaryParametrix

/-! A literal compactly localized physical inverse rotation. Ambient cutoff
smoothness is explicit, so derivatives remain bounded down to height zero. -/
set_option autoImplicit false
noncomputable section
namespace KWA3LocalizedNormalizedEnergyMultiplier
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA4FrameExtraction
open KWTargetBoundary KWMinimumTarget KWTargetApproximation
open KWA3LocalizedNormalizedEnergyJet KWA3RotationPhysical KWA3GaugeActualFirstJets
open KWA3StaticCommutator KWA3RotationAction Set Filter
open scoped ContDiff Topology
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

def localizedMatrix (d : Data) (s : Amplitude) (chi : Point → ℝ) (p : Point) : Rot :=
  chi p • (physicalRotation d s (boundaryPoint p)).transpose

theorem localized_matrix_correction (d : Data) (s : Amplitude) (chi : Point → ℝ)
    (v : Correction) : matrixCorrection (localizedMatrix d s chi) v=
      scalarMultiply chi (normalizeCorrection d s v) := by
  ext p i k <;>
    simp [matrixCorrection,localizedMatrix,scalarMultiply,normalizeCorrection,normalizeField,
      chartPoint,physicalRotation,KWA3GaugeRotation.inverseLinear,Matrix.mulVec,Matrix.vecMul,dotProduct,
      Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

theorem localizedMatrix_smooth (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s))
    (K : Set BoundaryPoint) (hK : K ⊆ physicalOrdinary d s)
    (chi : Point → ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hs : tsupport chi ⊆ {p | boundaryPoint p∈K}) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (localizedMatrix d s chi) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : boundaryPoint p∈physicalOrdinary d s
  · have hr := ((physical_rotation_smooth d s hg hQ).contDiffAt
        ((physicalOrdinary_open d s hg).mem_nhds hp)).comp p boundaryPoint_smooth.contDiffAt
    have ht : ContDiffAt ℝ (∞ : WithTop ℕ∞)
        (fun q : Point => (physicalRotation d s (boundaryPoint q)).transpose) p := by
      apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro j
      exact ((contDiffAt_pi.mp (contDiffAt_pi.mp hr j)) i)
    exact hc.contDiffAt.smul ht
  · have hn : p∉tsupport chi := fun hh => hp (hK (hs hh))
    have he := (not_mem_tsupport_iff_eventuallyEq.mp hn)
    apply (contDiffAt_const (c := (0 : Rot))).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    simp [localizedMatrix,hq]

theorem matrixFirstJet_continuous (M : Point → Rot)
    (hM : ContDiff ℝ (∞ : WithTop ℕ∞) M) : Continuous (matrixFirstJet M) := by
  apply hM.continuous.prodMk
  apply continuous_pi
  intro axis
  exact (continuous_apply 3).smul
    (((hM.fderiv_right (m := 0) (by simp)).continuous).clm_apply continuous_const)

def compactCylinder (K : Set BoundaryPoint) : Set Point :=
  {p | boundaryPoint p∈K ∧ p 3∈Icc (0 : ℝ) 1}

theorem compactCylinder_compact (K : Set BoundaryPoint) (hK : IsCompact K) :
    IsCompact (compactCylinder K) := by
  have he : compactCylinder K=(fun q : BoundaryPoint × ℝ=>extendPoint q.1 q.2) '' (K ×ˢ Icc (0:ℝ) 1) := by
    ext p
    constructor
    · intro hp
      refine ⟨(boundaryPoint p,p 3),hp,?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨⟨q,y⟩,hq,rfl⟩
      have hb : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
      exact ⟨by simpa only [hb] using hq.1,hq.2⟩
  rw [he]
  apply (hK.prod isCompact_Icc).image
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun q : BoundaryPoint × ℝ=>q.1 0)
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous (fun q : BoundaryPoint × ℝ=>q.1 1)
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous (fun q : BoundaryPoint × ℝ=>q.1 2)
    exact (continuous_apply 2).comp continuous_fst
  · exact continuous_snd

end KWA3LocalizedNormalizedEnergyMultiplier
