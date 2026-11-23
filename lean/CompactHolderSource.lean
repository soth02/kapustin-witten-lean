import CompactHolderSourceAlgebra

/-! Global half-Hölder regularity of the literal compact KW source. The
coefficient and forcing extensions are constructed from their smoothness on
the half-space; source regularity is a conclusion, never an input. -/
set_option autoImplicit false
noncomputable section
namespace KWCompactHolderSource
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA3ConstantPrincipalRows KWA3EuclideanCoordinates KWA3CoreIBP
open KWA3SmoothCoreTools
open KWLocalizedWeakSource KWWeakClifford KWActualWeakForce
open MeasureTheory Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem localized_smooth (chi : Point → ℝ) (hchi : scalarTest chi)
    (f : Point → E) (hf : ContDiffOn ℝ ∞ f halfSpace) :
    ContDiff ℝ ∞ (fun p => chi p • f p) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p∈halfSpace
  · exact hchi.1.contDiffAt.smul (hf.contDiffAt (halfSpace_open.mem_nhds hp))
  · have hn : p∉tsupport chi := fun hh => hp (hchi.2.2 hh)
    have he := not_mem_tsupport_iff_eventuallyEq.mp hn
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    simp [hq]

theorem localized_compact (chi : Point → ℝ) (hchi : scalarTest chi) (f : Point → E) :
    HasCompactSupport (fun p => chi p • f p) :=
  hchi.2.1.mono (by intro p hp hc; exact hp (by simp [hc]))

theorem localized_smooth_bounded_half_holder (chi : Point → ℝ) (hchi : scalarTest chi)
    (f : Point → E) (hf : ContDiffOn ℝ ∞ f halfSpace) :
    BoundedHalfHolder (fun p => chi p • f p) :=
  bounded_half_holder_smooth _ (localized_smooth chi hchi f hf) (localized_compact chi hchi f)

/-- Literal finite decomposition with the actual positive cutoff commutator
and negative force sign. Both the quadratic source and all eight rows remain. -/
theorem localized_source_decomposition (chi : Point → ℝ) (B v : Correction) (p : Point) :
    localizedSource chi B v p =
      -rowsMap ((chi p • physicalCoefficient B p) (correctionValue v p) +
        chi p • KWA2QuadraticAlgebra.bilinear (correctionValue v p) (correctionValue v p) +
        chi p • physicalForcing B p) +
      ∑i : Fin 4,axisMap i (D chi i p • fieldVector v p) := by
  change chi p • (-rowsMap (physicalCoefficient B p (correctionValue v p) +
    KWA2QuadraticAlgebra.bilinear (correctionValue v p) (correctionValue v p) +
    physicalForcing B p)) + (∑i : Fin 4,axisMap i (D chi i p • fieldVector v p)) = _
  simp only [ContinuousLinearMap.smul_apply,←smul_add,map_smul,smul_neg]

theorem localized_source_bounded_half_holder (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hV : ContDiffOn ℝ ∞ (physicalCoefficient B) halfSpace)
    (hF : ContDiffOn ℝ ∞ (physicalForcing B) halfSpace)
    (hv : BoundedHalfHolder (correctionValue v)) :
    BoundedHalfHolder (localizedSource chi B v) := by
  have hchiH := bounded_half_holder_smooth chi hchi.1 hchi.2.1
  have hVH := localized_smooth_bounded_half_holder chi hchi (physicalCoefficient B) hV
  have hFH := localized_smooth_bounded_half_holder chi hchi (physicalForcing B) hF
  have hlin := bounded_half_holder_apply (fun p => chi p • physicalCoefficient B p)
    (correctionValue v) hVH hv
  have hquad := bounded_half_holder_apply
    (fun p => KWA2QuadraticAlgebra.bilinear (correctionValue v p)) (correctionValue v)
    (bounded_half_holder_clm KWA2QuadraticAlgebra.bilinear (correctionValue v) hv) hv
  have hquadloc := bounded_half_holder_smul chi _ hchiH hquad
  have hraw := bounded_half_holder_add _ _ (bounded_half_holder_add _ _ hlin hquadloc) hFH
  have hforce := bounded_half_holder_neg _ (bounded_half_holder_clm rowsMap _ hraw)
  have hve : BoundedHalfHolder (fieldVector v) :=
    bounded_half_holder_clm euclideanState (correctionValue v) hv
  have hcomm : BoundedHalfHolder (fun p => ∑i : Fin 4,axisMap i (D chi i p • fieldVector v p)) := by
    apply bounded_half_holder_sum Finset.univ
    intro i _
    exact bounded_half_holder_clm (axisMap i) _ (bounded_half_holder_smul (D chi i)
      (fieldVector v) (bounded_half_holder_smooth _ (D_smooth chi hchi.1 i)
        (D_compact chi hchi.1 hchi.2.1 i)) hve)
  have hall := bounded_half_holder_add _ _ hforce hcomm
  convert hall using 1
  funext p
  exact localized_source_decomposition chi B v p

/-- The actual localized source is continuous, compact, and globally
half-Hölder from the displayed field bounds and smooth physical coefficients. -/
theorem actual_localized_source_holder (chi : Point → ℝ) (hchi : scalarTest chi)
    (B v : Correction) (hV : ContDiffOn ℝ ∞ (physicalCoefficient B) halfSpace)
    (hF : ContDiffOn ℝ ∞ (physicalForcing B) halfSpace)
    (A M : ℝ) (hA : 0≤A) (hM : 0≤M)
    (hb : ∀p,‖correctionValue v p‖≤A)
    (hh : ∀p q,‖correctionValue v p-correctionValue v q‖≤M*‖p-q‖^(1/2:ℝ)) :
    Continuous (localizedSource chi B v) ∧ HasCompactSupport (localizedSource chi B v) ∧
    ∃C : ℝ,0≤C ∧ ∀p q,‖localizedSource chi B v p-localizedSource chi B v q‖≤C*‖p-q‖^(1/2:ℝ) := by
  have hs := localized_source_bounded_half_holder chi hchi B v hV hF ⟨A,M,hA,hM,hb,hh⟩
  have hcont := bounded_half_holder_continuous _ hs
  obtain ⟨T,C,hT,hC,ht,hc⟩ := hs
  exact ⟨hcont,localizedSource_compact chi hchi B v,C,hC,hc⟩

end KWCompactHolderSource
