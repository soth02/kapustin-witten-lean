import A3ApproximationKnotBound

noncomputable section
namespace KWA3ApproximationKnotBoundary
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWTargetFermiCoreGeometry KWA3ApproximationKnotBound Set Filter
open scoped Topology

theorem zero_knotRead (d : Data) (j : Fin 2) (B : Correction) (p : Point) :
    knotRead d 0 j B p = correctionValue B p := by
  have he : fermiExtension d 0 j p = p := by
    ext i; fin_cases i <;> simp [fermiExtension,fermiMap_zero,extendPoint,boundaryPoint]
  apply Prod.ext <;> ext i k <;> fin_cases i <;>
    simp [knotRead,he,fermiFrame_zero,frameRead,Matrix.one_apply,Fin.sum_univ_four,correctionValue]

/-- The actual bent model limit, with one amplitude radius before both roots,
all time intervals and the full positive hemisphere. The scalar knot input
is exactly the existing I0 clause. No field boundary predicate is assumed. -/
theorem small_actual_approximation_K1 (d : Data) (hd : ValidData d)
    (hI : KWTargetScalarImport.I0 d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      K1 d s (approximation d s) := by
  obtain ⟨C,hC,rc,hrc,hb⟩ := small_knot_difference_bound d hd
  obtain ⟨rg,hrg,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨min rc rg,lt_min hrc hrg,?_⟩
  intro s hs j l u hlu
  have hgeom := (hg s (hs.trans_le (min_le_right _ _))).1
  have hbound := hb s (hs.trans_le (min_le_left _ _)) hgeom j
  have herr : TendstoUniformlyOn
      (fun r q => (r*q.2 2) • (knotRead d s j (approximation d s) (knotPoint d j r q) -
        correctionValue (staticBackground d) (knotPoint d j r q)))
      (fun _ => 0) (𝓝[>] 0) (Icc l u ×ˢ hemisphere) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    have ht : Tendsto (fun r : ℝ => C*amplitudeSize s*r) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuousAt_const.mul continuousAt_id :
        ContinuousAt (fun r : ℝ => C*amplitudeSize s*r) 0).tendsto.mono_left nhdsWithin_le_nhds
    have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < min d.r1 d.Y := (eventually_lt_nhds (lt_min hd.2.1 hd.2.2.2.2.1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht.eventually (eventually_lt_nhds hepsilon),hr,self_mem_nhdsWithin] with r he hr hp q hq
    simpa only [dist_zero_left] using (hbound r hp hr q hq.2).trans_lt he
  have hstatic := KWTargetKnotRates.estimate_implies_K1 d hd.1 hI.knots j l u hlu
  simp only [zero_knotRead] at hstatic
  have hsum := hstatic.add herr
  convert hsum using 1
  · funext r q
    simp only [Pi.add_apply]
    rw [←smul_add]
    congr 1
    abel
  · funext q
    exact (zero_add _).symm

end KWA3ApproximationKnotBoundary

