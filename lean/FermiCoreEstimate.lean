import FermiCartesianResidual
import FermiCurvatureBounds
import FermiResidualProfile

set_option autoImplicit false

/-! Quantitative reduction of the actual core error to a fixed scalar profile.
The profile is a fully defined function, not a supplied error bound.
No integrability or smallness of its singular background integral is assumed. -/
noncomputable section
namespace KWTargetFermiCoreEstimate
open KWTargetPerturbation KWTargetApproximation KWTargetSource KWTargetEnergy
open KWTargetFermiCoreGeometry KWTargetFermiCurvature KWTargetFermiResidualProfile
open KWTargetFermiRealizedResidual KWTargetFermiCartesianResidual
open KWTargetFermiCurvatureBounds KWMinimumTarget Set

/-- The scalar-background density is independent of the bending amplitude. -/
def profileDensity (d : Data) (epsilon : ℝ) (p : Point) : ℝ :=
  sourceDensity (weightedSource epsilon (profile d)) p

/-- Exact factorization of the weighted reference residual's 21 squares. -/
theorem residual_density_factor (d : Data) (s : Amplitude) (j : Fin 2)
    (p : Point) (epsilon : ℝ) :
    (∑ row : Fin 7, ∑ k : Fin 3,
      ((weight epsilon (p 3))⁻¹*residualExpression d s j p row k)^2)=
      (coefficient d s j p)^2*profileDensity d epsilon p := by
  simp only [profile_factor,Pi.smul_apply,smul_eq_mul,profileDensity,
    sourceDensity,weightedSource,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The actual physical source density, with every derivative already realized. -/
theorem actual_density_factor (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) (s : Amplitude) (hg : ValidGeometry d s) (j : Fin 2)
    (p : Point) (hp : p∈halfSpace) (hcore : boundaryPoint p∈core d j)
    (hy : p 3<d.Y) (epsilon : ℝ) :
    sourceDensity (weightedSource epsilon (approximationSource d s)) (collarMap d s p)=
      (coefficient d s j p)^2*profileDensity d epsilon p := by
  rw [approximation_weighted_density d hd hs hS1 s hg j p hp hcore hy epsilon]
  exact residual_density_factor d s j p epsilon

/-- A pointwise bound for the actual source. The profile density is defined,
not bounded or assumed integrable. Constants precede all amplitudes and points. -/
theorem small_bend_density_bound (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) :
    ∃ C:ℝ, 0≤C ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude, amplitudeSize s<rho →
      ValidGeometry d s ∧ ∀j:Fin 2, ∀p:Point, p∈halfSpace →
        boundaryPoint p∈core d j → p 3<d.Y → ∀epsilon:ℝ,
        sourceDensity (weightedSource epsilon (approximationSource d s)) (collarMap d s p)≤
          C^2*(amplitudeSize s)^2*profileDensity d epsilon p := by
  obtain ⟨C,hC,rho,hrho,hbound⟩ := curvature_bound d hd
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨C,hC,min rho rg,lt_min hrho hrg,?_⟩
  intro s hsize
  have hgeom := (hg s (hsize.trans_le (min_le_right _ _))).1
  refine ⟨hgeom,?_⟩
  intro j p hp hcore hy epsilon
  rw [actual_density_factor d hd hs hS1 s hgeom j p hp hcore hy epsilon]
  have h := hbound s (hsize.trans_le (min_le_left _ _)) j p hcore
  have hh : (coefficient d s j p)^2≤(C*amplitudeSize s)^2 := by
    calc
      (coefficient d s j p)^2 = |coefficient d s j p|^2 := (sq_abs _).symm
      _ ≤ (C*amplitudeSize s)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hnon : 0≤profileDensity d epsilon p := sourceDensity_nonneg _ _
  simpa [mul_pow,mul_assoc] using mul_le_mul_of_nonneg_right hh hnon

/-- Outside one fixed time interval the actual core source vanishes, for all
bends with valid geometry. This is a core support theorem, not a global one. -/
theorem core_time_support (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (hS1 : S1 d) :
    ∃ T:ℝ, 0<T ∧ ∀s:Amplitude, ValidGeometry d s → ∀j:Fin 2, ∀p:Point,
      p∈halfSpace → boundaryPoint p∈core d j → p 3<d.Y → p 0∉Icc (-T) T →
        approximationSource d s (collarMap d s p)=0 := by
  obtain ⟨T,hT,hzero⟩ := compact_time_support d hd
  refine ⟨T,hT,?_⟩
  intro s hg j p hp hcore hy ht
  rw [approximation_source d hd hs hS1 s hg j p hp hcore hy,
    profile_factor,hzero s j p ht]
  ext row k
  fin_cases row <;> simp [KWTargetFermiSourceTransport.rotateSource]

end KWTargetFermiCoreEstimate
