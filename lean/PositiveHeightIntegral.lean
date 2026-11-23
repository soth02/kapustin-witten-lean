import ApproximationSpatialSupport

/-! Finite-volume conversion for the actual source on the positive-height band.
The pointwise source estimate is an explicit intermediate premise; no singular
boundary estimate, coordinate-volume transformation, or inverse is assumed. -/
noncomputable section
namespace KWPositiveHeightIntegral
open KWTargetPerturbation KWTargetApproximation KWTargetBentSupport
open KWMinimumTarget KWTargetSource KWTargetEnergy MeasureTheory Set
open scoped ENNReal

def bandRegion (d : Data) : Set Point :=
  {p | boundaryPoint p ∈ window d ∧ d.Y ≤ p 3 ∧ p 3 ≤ 2*d.Y}

theorem band_compact (d : Data) (hd : ValidData d) : IsCompact (bandRegion d) := by
  have hc : Continuous (fun z : BoundaryPoint × ℝ => extendPoint z.1 z.2) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : BoundaryPoint × ℝ => z.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun z : BoundaryPoint × ℝ => z.1 1)
      exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun z : BoundaryPoint × ℝ => z.1 2)
      exact (continuous_apply 2).comp continuous_fst
    · exact continuous_snd
  have he : bandRegion d = (fun z : BoundaryPoint × ℝ => extendPoint z.1 z.2) ''
      (window d ×ˢ Icc d.Y (2*d.Y)) := by
    ext p
    constructor
    · intro hp
      refine ⟨(boundaryPoint p,p 3),⟨hp.1,hp.2⟩,?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨⟨q,y⟩,⟨hq,hy⟩,rfl⟩
      change boundaryPoint (extendPoint q y) ∈ window d ∧ d.Y ≤ y ∧ y ≤ 2*d.Y
      have hq' : boundaryPoint (extendPoint q y)=q := by
        ext i
        fin_cases i <;> rfl
      exact ⟨hq' ▸ hq,hy⟩
  rw [he]
  exact ((window_compact d hd).prod isCompact_Icc).image hc

private theorem inverse_weight_bounded (d : Data) (hd : ValidData d) (nu : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ y ∈ Icc d.Y (2*d.Y), |(weight nu y)⁻¹| ≤ W := by
  have hY : 0<d.Y := hd.2.2.2.2.1
  have hc : ContinuousOn (fun y : ℝ => (weight nu y)⁻¹) (Icc d.Y (2*d.Y)) := by
    intro y hy
    have hpos : 0<y := hY.trans_le hy.1
    have hden : 1+y ≠ 0 := ne_of_gt (by linarith)
    have hbase : 0<y/(1+y) := div_pos hpos (by linarith)
    exact (((continuousAt_id.div (continuousAt_const.add continuousAt_id) hden).rpow_const
      (Or.inl hbase.ne')).inv₀ (ne_of_gt (Real.rpow_pos_of_pos hbase nu))).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro y hy
  exact (hB y hy).trans (le_max_left _ _)

private theorem density_bound (nu W K a : ℝ) (E : Source) (p : Point)
    (hW : 0≤W) (hK : 0≤K) (ha : 0≤a)
    (hw : |(weight nu (p 3))⁻¹|≤W) (he : ‖E p‖≤K*a) :
    sourceDensity (weightedSource nu E) p ≤ 21*(W*K)^2*a^2 := by
  have hcomp (row : Fin 7) (k : Fin 3) :
      |weightedSource nu E p row k|≤W*K*a := by
    have he' : |E p row k|≤K*a := by
      exact ((norm_le_pi_norm (E p row) k).trans (norm_le_pi_norm (E p) row)).trans he
    change |(weight nu (p 3))⁻¹ * E p row k|≤W*K*a
    rw [abs_mul]
    exact (mul_le_mul hw he' (abs_nonneg _) hW).trans_eq (by ring)
  have hs (row : Fin 7) (k : Fin 3) :
      (weightedSource nu E p row k)^2≤(W*K*a)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg (weightedSource nu E p row k)) (by positivity)).2 (hcomp row k)
  calc
    sourceDensity (weightedSource nu E) p
        ≤ ∑ _row : Fin 7, ∑ _k : Fin 3, (W*K*a)^2 := by
          exact Finset.sum_le_sum (fun row _ => Finset.sum_le_sum (fun k _ => hs row k))
    _ = 21*(W*K)^2*a^2 := by simp; ring

/-- A finite constant is chosen before the amplitude and before the pointwise
premise. The integrand is the actual weighted Euclidean 21-component density.
No measurability premise is needed for this upper nonnegative-integral bound. -/
theorem band_integral_bound (d : Data) (hd : ValidData d) (nu K : ℝ) (hK : 0≤K) :
    ∃ C : ℝ, 0≤C ∧ ∀ s : Amplitude,
      (∀ p ∈ bandRegion d, ‖approximationSource d s p‖≤K*amplitudeSize s) →
      (∫⁻ p in bandRegion d,
        ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) p))
        ≤ ENNReal.ofReal (C*(amplitudeSize s)^2) := by
  obtain ⟨W,hW,hw⟩ := inverse_weight_bounded d hd nu
  have hcompact := band_compact d hd
  have hfinite : volume (bandRegion d)<⊤ := hcompact.measure_lt_top
  let C := 21*(W*K)^2*(volume (bandRegion d)).toReal
  refine ⟨C,by positivity,?_⟩
  intro s hs
  have ha : 0≤amplitudeSize s := by unfold amplitudeSize; positivity
  have hdens (p : Point) (hp : p∈bandRegion d) :
      sourceDensity (weightedSource nu (approximationSource d s)) p
        ≤21*(W*K)^2*(amplitudeSize s)^2 :=
    density_bound nu W K (amplitudeSize s) _ p hW hK ha (hw (p 3) hp.2) (hs p hp)
  calc
    (∫⁻ p in bandRegion d,
        ENNReal.ofReal (sourceDensity (weightedSource nu (approximationSource d s)) p))
      ≤ ∫⁻ _p in bandRegion d, ENNReal.ofReal (21*(W*K)^2*(amplitudeSize s)^2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hcompact.measurableSet] with p hp
        exact ENNReal.ofReal_le_ofReal (hdens p hp)
    _ = ENNReal.ofReal (C*(amplitudeSize s)^2) := by
      rw [setLIntegral_const, ←ENNReal.ofReal_toReal hfinite.ne,
        ←ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [C]
      ring

end KWPositiveHeightIntegral
