import FermiSourceTransport
import FermiCoreGeometry

/-! The actual 21-component source density and weighted ENNReal L2 norm
are unchanged by a point-dependent orthonormal Fermi rotation. This is a
fiber isometry, not a change of spatial variables. It assumes neither finite
norm nor measurability of a source, and does not identify the actual KW source
with a proposed Fermi expression. Volume comparison remains separate. -/
noncomputable section
namespace KWTargetFermiSourceNorm
open KWTargetFermiSourceTransport KWTargetSource KWTargetPerturbation
open KWTargetApproximation KWTargetFermiCoreGeometry KWTargetEnergy MeasureTheory

def cosine (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : ℝ :=
  (alpha d s j (p 0))⁻¹
def sine (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) : ℝ :=
  slope d s j (p 0)/alpha d s j (p 0)

/-- Actual normalized tangent components have unit length, for every amplitude.
The orientation and invertibility of the bend map are separate questions. -/
theorem fermi_rotation_unit (d : Data) (s : Amplitude) (j : Fin 2) (p : Point) :
    (cosine d s j p)^2+(sine d s j p)^2=1 := by
  have ha : alpha d s j (p 0)≠0 := by unfold alpha; positivity
  have hs : (alpha d s j (p 0))^2=1+(slope d s j (p 0))^2 :=
    Real.sq_sqrt (by positivity)
  dsimp [cosine,sine]
  field_simp
  nlinarith [hs]

def rotated (v b : Point → ℝ) (E : Source) : Source :=
  fun p => rotateSource (v p) (b p) (E p)

theorem density_rotation (v b : Point → ℝ) (E : Source) (p : Point)
    (hn : (v p)^2+(b p)^2=1) :
    sourceDensity (rotated v b E) p=sourceDensity E p :=
  source_square_sum (v p) (b p) hn (E p)

theorem weight_commutes (epsilon : ℝ) (v b : Point → ℝ) (E : Source) :
    weightedSource epsilon (rotated v b E)=rotated v b (weightedSource epsilon E) := by
  ext p row k
  fin_cases row <;>
    simp [weightedSource,rotated,rotateSource] <;> ring

/-- Equality of the actual weighted source norms, including infinite norms.
Only the half-space fiber rotations must be unit length. No source bound or
physical field equation is consumed or concluded. -/
theorem norm_rotation (epsilon : ℝ) (v b : Point → ℝ) (E : Source)
    (hn : ∀ p∈halfSpace, (v p)^2+(b p)^2=1) :
    sourceNorm epsilon (rotated v b E)=sourceNorm epsilon E := by
  unfold sourceNorm
  rw [weight_commutes]
  congr 1
  apply lintegral_congr_ae
  have hm : MeasurableSet halfSpace :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [ae_restrict_mem hm] with p hp
  rw [density_rotation v b (weightedSource epsilon E) p (hn p hp)]

/-- This specialization evaluates the rotation at the indexing point. For
physical coordinates P=F(q), use norm_rotation with cosine/sine composed with
F inverse; the raw reference-coordinate cosine(P) is not that physical frame. -/
theorem fermi_norm_rotation (d : Data) (s : Amplitude) (j : Fin 2)
    (epsilon : ℝ) (E : Source) :
    sourceNorm epsilon (rotated (cosine d s j) (sine d s j) E)=sourceNorm epsilon E :=
  norm_rotation epsilon _ _ E (fun p _ => fermi_rotation_unit d s j p)

end KWTargetFermiSourceNorm
