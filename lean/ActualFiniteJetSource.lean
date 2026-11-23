import FiniteHolderJetsClosure
import CompactHolderSource

/-! One arbitrary-order closure theorem for the literal nonlinear KW source.
The smooth coefficient extensions, quadratic term and positive cutoff
commutator keep the original 24-component field and eight-row conventions. -/
set_option autoImplicit false
noncomputable section
namespace KWActualFiniteJetSource
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA3ConstantPrincipalRows KWA3EuclideanCoordinates KWA3CoreIBP KWA3SmoothCoreTools
open KWLocalizedWeakSource KWWeakClifford KWActualWeakForce
open KWCompactHolderSource KWFiniteHolderJets
open MeasureTheory Set
open scoped ContDiff

/-- Source finite regularity is derived from the actual field jets. The
background coefficient and forcing require only their existing smoothness
on the half-space; the cutoff supplies the global smooth extensions. -/
theorem localized_source_finite_jets {alpha : ℝ} (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (n : ℕ) (chi : Point → ℝ) (hchi : scalarTest chi) (B v : Correction)
    (hV : ContDiffOn ℝ ∞ (physicalCoefficient B) halfSpace)
    (hF : ContDiffOn ℝ ∞ (physicalForcing B) halfSpace)
    (hv : FiniteHolderJets alpha n (correctionValue v)) :
    FiniteHolderJets alpha n (localizedSource chi B v) := by
  have hchiJ := jets_smooth_compact ha ha1 n hchi.1 hchi.2.1
  have hVJ := jets_smooth_compact ha ha1 n
    (localized_smooth chi hchi (physicalCoefficient B) hV)
    (localized_compact chi hchi (physicalCoefficient B))
  have hFJ := jets_smooth_compact ha ha1 n
    (localized_smooth chi hchi (physicalForcing B) hF)
    (localized_compact chi hchi (physicalForcing B))
  have hlin := jets_apply n hVJ hv
  have hquad := jets_apply n (jets_clm n KWA2QuadraticAlgebra.bilinear hv) hv
  have hquadloc := jets_smul n hchiJ hquad
  have hraw := jets_add n (jets_add n hlin hquadloc) hFJ
  have hforce := jets_neg n (jets_clm n rowsMap hraw)
  have hve : FiniteHolderJets alpha n (fieldVector v) := jets_clm n euclideanState hv
  have hcomm : FiniteHolderJets alpha n
      (fun p => ∑ i : Fin 4, axisMap i (D chi i p • fieldVector v p)) := by
    apply jets_sum n Finset.univ
    intro i _
    exact jets_clm n (axisMap i) (jets_smul n
      (jets_smooth_compact ha ha1 n (D_smooth chi hchi.1 i)
        (D_compact chi hchi.1 hchi.2.1 i)) hve)
  have hall := jets_add n hforce hcomm
  convert hall using 1
  funext p
  exact localized_source_decomposition chi B v p

theorem actual_localized_source_finite_jets {alpha : ℝ} (ha : 0 ≤ alpha) (ha1 : alpha ≤ 1)
    (n : ℕ) (chi : Point → ℝ) (hchi : scalarTest chi) (B v : Correction)
    (hV : ContDiffOn ℝ ∞ (physicalCoefficient B) halfSpace)
    (hF : ContDiffOn ℝ ∞ (physicalForcing B) halfSpace)
    (hv : FiniteHolderJets alpha n (correctionValue v)) :
    FiniteHolderJets alpha n (localizedSource chi B v) ∧
      HasCompactSupport (localizedSource chi B v) :=
  ⟨localized_source_finite_jets ha ha1 n chi hchi B v hV hF hv,
    localizedSource_compact chi hchi B v⟩

end KWActualFiniteJetSource
