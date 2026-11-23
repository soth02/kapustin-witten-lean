import PositiveHeightSource
import PositiveHeightBand

/-! The intermediate positive-height region left by the thin scalar collar.
The lower height is arbitrary and fixed before amplitudes. -/
noncomputable section
namespace KWOrdinaryMiddleBand
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetSource
open KWTargetEnergy KWTargetBentSupport MeasureTheory Set
open scoped ENNReal

def slabRegion (d : Data) (eta : ℝ) : Set Point :=
  {p | boundaryPoint p ∈ window d ∧ eta ≤ p 3 ∧ p 3 ≤ 2*d.Y}

theorem slab_compact (d : Data) (hd : ValidData d) (eta : ℝ) :
    IsCompact (slabRegion d eta) := by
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
  have he : slabRegion d eta = (fun z : BoundaryPoint × ℝ => extendPoint z.1 z.2) ''
      (window d ×ˢ Icc eta (2*d.Y)) := by
    ext p
    constructor
    · intro hp
      refine ⟨(boundaryPoint p,p 3),⟨hp.1,hp.2⟩,?_⟩
      ext i
      fin_cases i <;> rfl
    · rintro ⟨⟨q,y⟩,⟨hq,hy⟩,rfl⟩
      change boundaryPoint (extendPoint q y) ∈ window d ∧ eta ≤ y ∧ y ≤ 2*d.Y
      have hq' : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
      exact ⟨hq' ▸ hq,hy⟩
  rw [he]
  exact ((window_compact d hd).prod isCompact_Icc).image hc

/-- Actual source estimate on a compact set inside the half-space. This
discharges the pointwise premise using the proved joint source regularity. -/
theorem compact_weighted_integral (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) (nu : ℝ)
    (K : Set Point) (hK : IsCompact K) (hhalf : K ⊆ halfSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho →
      (∫⁻ p in K, ENNReal.ofReal
        (sourceDensity (weightedSource nu (approximationSource d s)) p)) ≤
      ENNReal.ofReal (C*(amplitudeSize s)^2) := by
  obtain ⟨B,hB,rho,hrho,hsource⟩ :=
    KWPositiveHeightSource.compact_source_bound d hd hs hS1 K hK hhalf
  have hwc : ContinuousOn (fun p : Point => (weight nu (p 3))⁻¹) K := by
    intro p hp
    have hy : 0<p 3 := hhalf hp
    have hden : 1+p 3 ≠ 0 := ne_of_gt (by linarith)
    have hbase : 0<p 3/(1+p 3) := div_pos hy (by linarith)
    have hfun : ContinuousAt (fun q : Point => q 3/(1+q 3)) p :=
      (continuous_apply 3).continuousAt.div
        (continuousAt_const.add (continuous_apply 3).continuousAt) hden
    have hpow : ContinuousAt (fun q : Point => (q 3/(1+q 3))^nu) p :=
      hfun.rpow_const (Or.inl hbase.ne')
    exact (hpow.inv₀ (ne_of_gt (Real.rpow_pos_of_pos hbase nu))).continuousWithinAt
  obtain ⟨W,hW⟩ := hK.exists_bound_of_continuousOn hwc
  let W' := max W 0
  let C := 21*(W'*B)^2*(volume K).toReal
  have hfinite : volume K < ⊤ := hK.measure_lt_top
  refine ⟨C,by positivity,rho,hrho,?_⟩
  intro s hsmall
  have ha : 0≤amplitudeSize s := by unfold amplitudeSize; positivity
  have hcoeff (p : Point) (hp : p∈K) (row : Fin 7) (k : Fin 3) :
      |weightedSource nu (approximationSource d s) p row k|≤W'*B*amplitudeSize s := by
    have hb : |approximationSource d s p row k|≤B*amplitudeSize s :=
      ((norm_le_pi_norm (approximationSource d s p row) k).trans
        (norm_le_pi_norm (approximationSource d s p) row)).trans (hsource s hsmall p hp)
    have hw : |(weight nu (p 3))⁻¹|≤W' := (hW p hp).trans (le_max_left _ _)
    change |(weight nu (p 3))⁻¹ * approximationSource d s p row k|≤_
    rw [abs_mul]
    exact (mul_le_mul hw hb (abs_nonneg _) (le_max_right _ _)).trans_eq (by ring)
  have hdens (p : Point) (hp : p∈K) :
      sourceDensity (weightedSource nu (approximationSource d s)) p ≤
        21*(W'*B)^2*(amplitudeSize s)^2 := by
    have hh (row : Fin 7) (k : Fin 3) :
        (weightedSource nu (approximationSource d s) p row k)^2 ≤
          (W'*B*amplitudeSize s)^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by dsimp [W']; positivity)).2
        (hcoeff p hp row k)
    calc
      _ ≤ ∑ _row : Fin 7, ∑ _k : Fin 3, (W'*B*amplitudeSize s)^2 :=
        Finset.sum_le_sum (fun row _ => Finset.sum_le_sum (fun k _ => hh row k))
      _ = _ := by simp; ring
  calc
    _ ≤ ∫⁻ _p in K, ENNReal.ofReal (21*(W'*B)^2*(amplitudeSize s)^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
      exact ENNReal.ofReal_le_ofReal (hdens p hp)
    _ = _ := by
      rw [setLIntegral_const, ←ENNReal.ofReal_toReal hfinite.ne,
        ←ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [C]
      ring

/-- Every fixed positive height, not only the interpolation height Y, can be
used as the lower cutoff. This covers the intermediate slab η ≤ y ≤ Y. -/
theorem above_positive_height (d : Data) (hd : ValidData d)
    (hs : ScalarSmooth d) (hS1 : S1 d) (nu eta : ℝ) (heta : 0<eta) :
    ∃ C : ℝ, 0≤C ∧ ∃rho : ℝ, 0<rho ∧ ∀s : Amplitude,
      amplitudeSize s<rho →
      (∫⁻ p in {p : Point | eta≤p 3}, ENNReal.ofReal
        (sourceDensity (weightedSource nu (approximationSource d s)) p)) ≤
      ENNReal.ofReal (C*(amplitudeSize s)^2) := by
  have hh : slabRegion d eta ⊆ halfSpace := fun p hp => heta.trans_le hp.2.1
  obtain ⟨C,hC,rho,hrho,hbound⟩ :=
    compact_weighted_integral d hd hs hS1 nu _ (slab_compact d hd eta) hh
  obtain ⟨r,hr,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨C,hC,min rho r,lt_min hrho hr,?_⟩
  intro s hsmall
  have hgeom := (hg s (hsmall.trans_le (min_le_right _ _))).1
  have hm : MeasurableSet {p : Point | eta≤p 3} :=
    (isClosed_le continuous_const (continuous_apply 3)).measurableSet
  have he :
      (∫⁻ p in {p : Point | eta≤p 3}, ENNReal.ofReal
        (sourceDensity (weightedSource nu (approximationSource d s)) p)) =
      (∫⁻ p in slabRegion d eta, ENNReal.ofReal
        (sourceDensity (weightedSource nu (approximationSource d s)) p)) := by
    rw [←lintegral_indicator hm, ←lintegral_indicator (slab_compact d hd eta).measurableSet]
    apply lintegral_congr
    intro p
    by_cases hlo : eta≤p 3
    · by_cases hwin : boundaryPoint p∈window d
      · by_cases hhi : p 3≤2*d.Y
        · simp [slabRegion,hlo,hwin,hhi]
        · have hz := KWTargetApproximationSupport.source_high_zero d hd hs hS1 s p
            (lt_of_not_ge hhi)
          simp [slabRegion,hlo,hwin,hhi,sourceDensity,weightedSource,hz]
      · have hz := KWTargetApproximationSpatialSupport.source_outside_zero d hd hs hS1 s
          hgeom p (heta.trans_le hlo) hwin
        simp [slabRegion,hlo,hwin,sourceDensity,weightedSource,hz]
    · simp [slabRegion,hlo]
  rw [he]
  exact hbound s (hsmall.trans_le (min_le_left _ _))

end KWOrdinaryMiddleBand
