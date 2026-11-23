import MinimumTarget

/-! Actual seven-row KW source and its extended nonnegative weighted L2 norm.
There are six independent two-form rows and the physical negative codivergence,
each with three real Lie-algebra coefficients. No correction energy, affine
gauge row, source bound, completion, inverse, or existence result is substituted. -/
noncomputable section
namespace KWTargetSource
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWStaticKWAlgebra KWStaticKWReconstruction KWTargetEnergy MeasureTheory
open scoped ENNReal

abbrev SourceValue := Fin 7 → Fin 3 → ℝ
abbrev Source := Point → SourceValue

/-- Row order: 01,02,03,12,13,23,G. Every jet is an actual coordinate derivative. -/
def source (field : Correction) (p : Point) : SourceValue :=
  let A := field.1 p
  let Phi := field.2 p
  let dA := derivatives field.1 p
  let dPhi := derivatives field.2 p
  ![kwRow A Phi dA dPhi 0 1,kwRow A Phi dA dPhi 0 2,
    kwRow A Phi dA dPhi 0 3,kwRow A Phi dA dPhi 1 2,
    kwRow A Phi dA dPhi 1 3,kwRow A Phi dA dPhi 2 3,
    codivergence A Phi dPhi]

def approximationSource (d : Data) (s : Amplitude) : Source :=
  source (approximation d s)

/-- Euclidean sum of squares over 21 real coefficients, not a Pi norm. -/
def sourceDensity (E : Source) (p : Point) : ℝ :=
  ∑ row : Fin 7, ∑ k : Fin 3, (E p row k)^2

def weightedSource (epsilon : ℝ) (E : Source) : Source :=
  fun p row k => (weight epsilon (p 3))⁻¹*E p row k

/-- Extended nonnegative L2 norm: infinity is allowed. Only y>0 is integrated.
There are no derivatives of the source or Hardy terms in this definition. -/
def sourceNorm (epsilon : ℝ) (E : Source) : ℝ≥0∞ :=
  (∫⁻ p, ENNReal.ofReal (sourceDensity (weightedSource epsilon E) p)
    ∂halfSpaceMeasure) ^ (1/2 : ℝ)

private theorem kw_diag (A Phi : Fields) (dA dPhi : Jets) (i : Fin 4) :
    kwRow A Phi dA dPhi i i=0 := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [kwRow,curvature,hodge,bracket] <;> ring

set_option maxHeartbeats 0 in
private theorem kw_swap (A Phi : Fields) (dA dPhi : Jets) (i j : Fin 4) :
    kwRow A Phi dA dPhi i j= -kwRow A Phi dA dPhi j i := by
  fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
    simp [kwRow,curvature,KWStaticKWAlgebra.exterior,hodge,bracket] <;> ring

private theorem kw_zero_swap (A Phi : Fields) (dA dPhi : Jets) (i j : Fin 4)
    (h : kwRow A Phi dA dPhi i j=0) : kwRow A Phi dA dPhi j i=0 := by
  rw [kw_swap,h,neg_zero]

/-- Pointwise equivalence with every actual Cartesian KW row, including G. -/
theorem source_zero_iff_FullKW (field : Correction) (p : Point) :
    source field p=0 ↔ FullKW field.1 field.2 p := by
  constructor
  · intro h
    have h01 := congrFun h 0
    have h02 := congrFun h 1
    have h03 := congrFun h 2
    have h12 := congrFun h 3
    have h13 := congrFun h 4
    have h23 := congrFun h 5
    have hG : codivergence (field.1 p) (field.2 p) (derivatives field.2 p)=0 := by
      simpa [source] using congrFun h (6 : Fin 7)
    simp only [source] at h01 h02 h03 h12 h13 h23 hG
    change kwRow (field.1 p) (field.2 p) (derivatives field.1 p) (derivatives field.2 p) 0 1=0 at h01
    change kwRow (field.1 p) (field.2 p) (derivatives field.1 p) (derivatives field.2 p) 0 2=0 at h02
    change kwRow (field.1 p) (field.2 p) (derivatives field.1 p) (derivatives field.2 p) 0 3=0 at h03
    change kwRow (field.1 p) (field.2 p) (derivatives field.1 p) (derivatives field.2 p) 1 2=0 at h12
    change kwRow (field.1 p) (field.2 p) (derivatives field.1 p) (derivatives field.2 p) 1 3=0 at h13
    change kwRow (field.1 p) (field.2 p) (derivatives field.1 p) (derivatives field.2 p) 2 3=0 at h23
    refine ⟨?_,hG⟩
    intro i j
    fin_cases i <;> fin_cases j
    · exact kw_diag _ _ _ _ _
    · exact h01
    · exact h02
    · exact h03
    · exact kw_zero_swap _ _ _ _ _ _ h01
    · exact kw_diag _ _ _ _ _
    · exact h12
    · exact h13
    · exact kw_zero_swap _ _ _ _ _ _ h02
    · exact kw_zero_swap _ _ _ _ _ _ h12
    · exact kw_diag _ _ _ _ _
    · exact h23
    · exact kw_zero_swap _ _ _ _ _ _ h03
    · exact kw_zero_swap _ _ _ _ _ _ h13
    · exact kw_zero_swap _ _ _ _ _ _ h23
    · exact kw_diag _ _ _ _ _
  · rintro ⟨hQ,hG⟩
    funext row
    fin_cases row <;> simp [source,hQ,hG]

/-- This is pointwise vanishing on the half-space, not merely almost everywhere. -/
theorem source_zero_on_halfSpace_iff (field : Correction) :
    Set.EqOn (source field) 0 halfSpace ↔
      ∀ p∈halfSpace, FullKW field.1 field.2 p := by
  constructor
  · intro h p hp
    exact (source_zero_iff_FullKW field p).mp (h hp)
  · intro h p hp
    exact (source_zero_iff_FullKW field p).mpr (h p hp)

theorem sourceDensity_nonneg (E : Source) (p : Point) :
    0≤sourceDensity E p := by
  exact Finset.sum_nonneg (fun row _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))

/-- The density detects every one of the 21 coefficients. -/
theorem sourceDensity_eq_zero_iff (E : Source) (p : Point) :
    sourceDensity E p=0 ↔ E p=0 := by
  constructor
  · intro h
    have hr := (Finset.sum_eq_zero_iff_of_nonneg
      (fun row (_ : row∈(Finset.univ : Finset (Fin 7))) =>
        Finset.sum_nonneg (fun k _ => sq_nonneg (E p row k)))).mp h
    funext row k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k (_ : k∈(Finset.univ : Finset (Fin 3))) => sq_nonneg (E p row k))).mp
      (hr row (Finset.mem_univ row))
    exact pow_eq_zero (hk k (Finset.mem_univ k))
  · intro h
    simp [sourceDensity,h]

/-- A source vanishing on the physical half-space has zero norm for any weight.
No assertion in the reverse direction identifies almost-everywhere and pointwise data. -/
theorem sourceNorm_eq_zero_of_eqOn (epsilon : ℝ) (E : Source)
    (h : Set.EqOn E 0 halfSpace) : sourceNorm epsilon E=0 := by
  have hm : MeasurableSet halfSpace :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  have he : (fun p => ENNReal.ofReal (sourceDensity (weightedSource epsilon E) p))
      =ᵐ[halfSpaceMeasure] (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem hm] with p hp
    have hz := h hp
    simp [sourceDensity,weightedSource,hz]
  rw [sourceNorm,lintegral_congr_ae he,lintegral_zero]
  exact ENNReal.zero_rpow_of_pos (by norm_num)

/-- Zero-bend source, from actual scalar smoothness and PDE only. -/
theorem approximationSource_zero (d : Data) (hsmooth : ScalarSmooth d) (hpde : S1 d)
    (p : Point) (hp : p∈halfSpace) : approximationSource d 0 p=0 := by
  apply (source_zero_iff_FullKW (approximation d 0) p).mpr
  simpa only [EquationsOn,addCorrection,add_zero] using static_equations d hsmooth hpde p hp

/-- The actual approximation's weighted source norm vanishes at zero amplitude.
No separation, cutoff, stronger scalar rate, or existence premise is needed. -/
theorem approximationSource_norm_zero (d : Data) (epsilon : ℝ)
    (hsmooth : ScalarSmooth d) (hpde : S1 d) :
    sourceNorm epsilon (approximationSource d 0)=0 := by
  apply sourceNorm_eq_zero_of_eqOn
  intro p hp
  exact approximationSource_zero d hsmooth hpde p hp

end KWTargetSource
