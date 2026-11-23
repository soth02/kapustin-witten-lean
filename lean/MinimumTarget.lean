import BoundaryConclusions
import JointC2Reconstruction
import StaticMonodromy

/-! A specification, not a proof of bent KW existence or uniqueness.
The static validation proves only Good, retaining its explicit scalar PDE,
smoothness, and three static field-limit hypotheses. -/
noncomputable section
namespace KWMinimumTarget
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWTargetBoundary
open Filter Set
open scoped Topology ContDiff

def scalarHalfSpace : Set KWCoordinateLaplacian.Point := {p | 0 < p.2.2}

def ScalarSmooth (d : Data) : Prop :=
  ContDiffOn ℝ (∞ : WithTop ℕ∞) d.scalar scalarHalfSpace

def S1 (d : Data) : Prop :=
  ∀ p ∈ scalarHalfSpace,
    KWCoordinateLaplacian.scalarResidual
      (KWPolynomialKWReconstruction.potential (roots d)) d.scalar p = 0

def S2 (d : Data) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ halfSpace,
    |U d p-Real.log (p 3*distanceProduct d p)| ≤ M

def S3 (d : Data) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
    TendstoUniformlyOn
      (fun y q => U d (extendPoint q y)-Real.log (y*boundaryModulus d q))
      (fun _ => 0) (𝓝[>] 0) K

def ScalarData (d : Data) : Prop := ScalarSmooth d ∧ S1 d ∧ S2 d ∧ S3 d

def amplitudeSize (s : Amplitude) : ℝ := |s 0|+|s 1|
def alignedCorrection (d : Data) (s : Amplitude) (v : Correction) : Correction :=
  correctionPullback (alignment d s) v

def GaugeOn (d : Data) (s : Amplitude) (v : Correction) : Prop :=
  ∀ p ∈ halfSpace, gaugeRow (approximation d s) v p=0

def EquationsOn (d : Data) (s : Amplitude) (v : Correction) : Prop :=
  ∀ p ∈ halfSpace,
    KWStaticKWReconstruction.FullKW (addCorrection (approximation d s) v).1
      (addCorrection (approximation d s) v).2 p

def Good (d : Data) (epsilon C : ℝ) (s : Amplitude) (v : Correction) : Prop :=
  SmoothCorrection v ∧
  CoreApproximable (alignedCorrection d s v) ∧
  CoreApproximable (weightedCorrection epsilon (alignedCorrection d s v)) ∧
  energy (alignedCorrection d s v)+weightedEnergy epsilon (alignedCorrection d s v)
    ≤ ENNReal.ofReal (C*amplitudeSize s) ∧
  GaugeOn d s v ∧ EquationsOn d s v ∧
  O1 d s (addCorrection (approximation d s) v) ∧
  O2 d s (addCorrection (approximation d s) v) ∧
  K1 d s (addCorrection (approximation d s) v) ∧
  H1 d s (addCorrection (approximation d s) v) ∧
  E1 d (addCorrection (approximation d s) v)

/-- Fixed-radius unweighted class. No boundary/weighted/core conclusions
are imposed on competitors. Equality is only required on the half-space. -/
def Competitor (d : Data) (r₀ : ℝ) (s : Amplitude) (v : Correction) : Prop :=
  SmoothCorrection v ∧ GaugeOn d s v ∧ EquationsOn d s v ∧
    energy (alignedCorrection d s v) ≤ ENNReal.ofReal r₀

def Unique (d : Data) (r₀ : ℝ) (s : Amplitude) : Prop :=
  ∀ v v' : Correction, Competitor d r₀ s v → Competitor d r₀ s v' →
    AgreeOnHalfSpace v v'

/-- All four constants are chosen before any amplitudes. This is only the
minimum target statement; no imported analytic theorem is an opaque flag. -/
def MinimumKWTarget (d : Data) : Prop :=
  ValidData d → ScalarData d →
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon < 1/4 ∧
    ∃ C : ℝ, 0 ≤ C ∧
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
    ∃ r₀ : ℝ, 0 < r₀ ∧ C*ρ₀ ≤ r₀ ∧
    ∀ s : Amplitude, amplitudeSize s < ρ₀ →
      ValidGeometry d s ∧ (∃ v : Correction, Good d epsilon C s v) ∧ Unique d r₀ s

theorem amplitudeSize_zero : amplitudeSize 0 = 0 := by simp [amplitudeSize]

/-- The scalar PDE reaches all seven actual Cartesian rows through the
already certified static reconstruction and its genuine derivative jets. -/
theorem static_equations (d : Data) (hsmooth : ScalarSmooth d) (hpde : S1 d) :
    EquationsOn d 0 0 := by
  intro p hp
  have ho : IsOpen scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  have hsp : KWScalarCoordinateBridge.spatialPoint p ∈ scalarHalfSpace := hp
  have hu : ContDiffAt ℝ 2 d.scalar (KWScalarCoordinateBridge.spatialPoint p) :=
    (hsmooth.contDiffAt (ho.mem_nhds hsp)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hh := KWJointC2Reconstruction.hessian_symmetric d.scalar p hu
  have hkw := (KWSpatialReconstructionJets.spatial_finite_root_reconstruction_iff
    (roots d) d.scalar p (KWJointC2Reconstruction.hessian d.scalar p)
    (KWJointC2Reconstruction.scalar_spatial_jets d.scalar p hu)
    (KWJointC2Reconstruction.gradient_spatial_jets d.scalar p hu)
    (hh 0 2) (hh 1 2)).mpr (hpde _ hsp)
  simpa [addCorrection,approximation_zero,staticBackground,U,Pr,KWTargetApproximation.Pi] using hkw

theorem zero_gauge (d : Data) (s : Amplitude) : GaugeOn d s 0 := by
  intro p hp
  exact gauge_zero _ _

theorem O2_on_loop (d : Data) (s : Amplitude) (field : Correction)
    (h : O2 d s field) (γ : OrdinaryLoop d) (j : ℕ) (hj : j < γ.count) :
    TendstoUniformlyOn (fun y t => tangentialRead d s field.1 (γ.segment j t) y)
      (fun t => ordinaryB d s (γ.segment j t)) (𝓝[>] 0) (Icc 0 1) := by
  have hc : IsCompact (γ.segment j '' Icc (0:ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn (γ.regular j hj).continuousOn
  have ha : γ.segment j '' Icc (0:ℝ) 1 ⊆ ordinaryBoundary d := by
    rintro q ⟨t,ht,rfl⟩
    exact γ.avoids j hj t ht
  apply ((h _ hc ha).comp (γ.segment j)).mono
  intro t ht
  exact ⟨t,ht,rfl⟩

/-- The Good energy bound places the produced field in the fixed-radius
uniqueness class. This proves no uniqueness or existence. -/
theorem good_is_competitor (d : Data) (epsilon C ρ₀ r₀ : ℝ)
    (s : Amplitude) (v : Correction) (hC : 0 ≤ C)
    (hs : amplitudeSize s < ρ₀) (hr : C*ρ₀ ≤ r₀)
    (h : Good d epsilon C s v) : Competitor d r₀ s v := by
  rcases h with ⟨hv,hcore,hwcore,hbound,hg,hkw,ho1,ho2,hk,hh,he⟩
  refine ⟨hv,hg,hkw,?_⟩
  calc
    energy (alignedCorrection d s v) ≤
        energy (alignedCorrection d s v)+weightedEnergy epsilon (alignedCorrection d s v) :=
      le_self_add
    _ ≤ ENNReal.ofReal (C*amplitudeSize s) := hbound
    _ ≤ ENNReal.ofReal r₀ := ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left hs.le hC).trans hr)

/-- Static validation ONLY. The consumed hypotheses are scalar C-infinity,
the scalar PDE, and the actual static O1/O2/K1 field limits. No uniqueness,
existence of the scalar, or universal-amplitude target is proved. -/
theorem static_validation (d : Data) (epsilon C : ℝ)
    (hsmooth : ScalarSmooth d) (hpde : S1 d)
    (ho1 : O1 d 0 (staticBackground d))
    (ho2 : O2 d 0 (staticBackground d))
    (hk1 : K1 d 0 (staticBackground d)) : Good d epsilon C 0 0 := by
  have hz : alignedCorrection d 0 0 = 0 := correctionPullback_zero _
  have hw : weightedCorrection epsilon (0 : Correction) = 0 := by
    ext p i k <;> simp [weightedCorrection]
  have ha : addCorrection (approximation d 0) 0 = staticBackground d := by
    simp [addCorrection,approximation_zero]
  have hh : H1 d 0 (staticBackground d) := by
    intro γ
    exact ⟨fun j hj => O2_on_loop d 0 (staticBackground d) ho2 γ j hj,
      KWTargetStaticMonodromy.prescribed_monodromy_zero d γ⟩
  refine ⟨?_,?_,?_,?_,zero_gauge d 0,static_equations d hsmooth hpde,?_,?_,?_,?_,?_⟩
  · change ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun _ : Point => (0 : KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields)) halfSpace
    exact contDiffOn_const
  · rw [hz]; exact core_zero
  · rw [hz,hw]; exact core_zero
  · simp [hz,energy_zero,weighted_zero,amplitudeSize_zero]
  · simpa only [ha] using ho1
  · simpa only [ha] using ho2
  · simpa only [ha] using hk1
  · simpa only [ha] using hh
  · simpa only [ha] using E1_static d

end KWMinimumTarget
