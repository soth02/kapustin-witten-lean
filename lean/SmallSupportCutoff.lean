import A3EuclideanInteriorEntry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option autoImplicit false
namespace KWP4LocalCutoff
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

theorem euclideanBall_open (p : Point) (r : ℝ) : IsOpen (euclideanBall p r) := by
  exact isOpen_lt ((PiLp.continuous_equiv_symm 2 (fun _ : Fin 4=>ℝ)).comp
    (continuous_id.sub continuous_const)).norm continuous_const

/-- The smallness required for absorption can be obtained on the support of a
genuine smooth cutoff at every interior point of the original weak field. -/
theorem entry_small_support_cutoff (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (p : Point) (hp : p∈halfSpace) (δ : ℝ≥0∞) (hδ : 0<δ) :
    ∃η : Point→ℝ,scalarTest η ∧ (∀q,0≤η q∧η q≤1) ∧ η p=1 ∧
      eLpNorm (euclideanState ∘ correctionValue (physicalField d s nu X)) 4
        (halfSpaceMeasure.restrict (tsupport η))<δ := by
  obtain ⟨r,hr,hrH,hn⟩ := he.2.2.2.1 p hp δ hδ
  have hpr : p∈euclideanBall p r := by
    change ‖(WithLp.equiv 2 Point).symm (p-p)‖<r
    rw [sub_self]
    change ‖(0:EuclideanSpace ℝ (Fin 4))‖<r
    simpa only [norm_zero] using hr
  obtain ⟨η,hs,hc,hd,hrange,hη⟩ :=
    exists_smooth_tsupport_subset ((euclideanBall_open p r).mem_nhds hpr)
  refine ⟨η,⟨hd,hc,hs.trans hrH⟩,fun q=>hrange (mem_range_self q),hη,?_⟩
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)).trans_lt hn

theorem cutoff_positive_neighborhood (η : Point→ℝ) (he : scalarTest η)
    (p : Point) (hp : η p=1) :
    IsOpen {q | (1/2:ℝ)<η q} ∧ p∈{q | (1/2:ℝ)<η q} ∧
      {q | (1/2:ℝ)<η q}⊆halfSpace := by
  refine ⟨isOpen_lt continuous_const he.1.continuous,by simpa only [mem_setOf_eq,hp] using
    (by norm_num : (1/2:ℝ)<1),?_⟩
  intro q hq
  apply he.2.2
  apply subset_tsupport η
  change η q≠0
  linarith [show (1/2:ℝ)<η q from hq]

end KWP4LocalCutoff
