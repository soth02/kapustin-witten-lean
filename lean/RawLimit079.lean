/-
Packet 079, lane C: the RAW-limit supplier.

Two independent facts about the ACTUAL raw density `density067` of the actual
mode-one trace profile:

* `density_continuousOn079` : the raw density is continuous on the open interior
  `(0,1)`.  This is assembled from the ACCEPTED 061 compact regularity lemmas
  (`continuousOn_K061/V061/F061`) through the accepted pointwise splitting
  `pointwise_E061`, and localised to the open interval; it reuses the accepted 067
  coordinate-continuity facts, which come from clause 1 of `D1Spec066`.

* `raw_integral_eq_Q067_079` : ASSUMING ONLY raw `IntegrableOn` of that same raw
  density on `(0,1)` (in addition to the original core/radius/mode hypotheses),
  the raw Lebesgue integral over `(0,1)` equals the accepted `Q067`.

The second proof uses the accepted 070 improper limit with its exact left filter
`nhdsWithin 1 (Iio 1)`, continuity of the primitive up to the null endpoint, and
uniqueness of limits.  The lower cutoff is removed by RAW collar vanishing, proved
here from `coords_zero067` and `pointwise_E061` -- NOT transported from the shifted
integrand `shifted067`, which is a different function.
-/
import ActualModeOne070

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWLaneC079

open KWActual070 KWA3StaticSlices KWA3SliceCore
open KWGlobal067 KWPole066 KWCompact061 KWDensity055 KWProjector054 KWPicone053
open MeasureTheory intervalIntegral
open scoped Topology

/-! ## 1. Continuity of the ACTUAL raw density -/

/-- On a compact subinterval of the interior the raw density is continuous: the accepted
061 splitting `E = K + V + F` plus the accepted 061 continuity of the three pieces, fed by
the accepted 067 coordinate-continuity facts of a `D1Spec066` profile. -/
theorem continuousOn_density067_Icc {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ContinuousOn (density067 ζ) (Set.Icc a b) := by
  have hu := continuousOn_u067 hζ.1 ha hb
  have hv := continuousOn_v067 hζ.1 ha hb
  have hud := continuousOn_ud067 hζ.1 ha hb
  have hvd := continuousOn_vd067 hζ.1 ha hb
  have hK := continuousOn_K061 ha hab hb hud hvd
  have hV := continuousOn_V061 ha hab hb hu hv
  have hF := continuousOn_F061 ha hab hb hu hv hud hvd
  refine ((hK.add hV).add hF).congr ?_
  intro t ht
  exact pointwise_E061 (lt_of_lt_of_le ha ht.1) (lt_of_le_of_lt ht.2 hb)

/-- The raw density of a `D1Spec066` profile is continuous on the whole open interior. -/
theorem continuousOn_density067_Ioo {ζ : ℝ → Fin 24 → ℂ} (hζ : D1Spec066 ζ) :
    ContinuousOn (density067 ζ) (Set.Ioo (0 : ℝ) 1) := by
  intro x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have ha : 0 < x / 2 := by linarith
  have hax : x / 2 < x := by linarith
  have hxb : x < (x + 1) / 2 := by linarith
  have hb : (x + 1) / 2 < 1 := by linarith
  have hab : x / 2 ≤ (x + 1) / 2 := le_of_lt (lt_trans hax hxb)
  have hmem : Set.Icc (x / 2) ((x + 1) / 2) ∈ 𝓝 x := Icc_mem_nhds hax hxb
  exact ((continuousOn_density067_Icc hζ ha hab hb).continuousAt hmem).continuousWithinAt

/-- **Lane C output 1.**  The raw density of the ACTUAL selected-pair trace profile is
continuous on the open interior.  No integrability, sign or chart hypothesis. -/
theorem density_continuousOn079 (vR vI : SliceCorrection) (hR : SliceCore vR)
    (hI : SliceCore vI) (r : ℝ) (hr : 0 < r) (hm : ModeOneTrace070 vR vI r) :
    ContinuousOn (KWGlobal067.density067 (KWActual070.traceProfile070 vR vI r))
      (Set.Ioo (0 : ℝ) 1) :=
  continuousOn_density067_Ioo
    (KWActualModeOne070.d1_of_actual_mode_one070 vR vI hR hI r hr hm)

/-! ## 2. RAW collar vanishing (not transported from the shifted integrand) -/

/-- On the profile's own open collar the RAW density vanishes.  Proved from
`coords_zero067` through the accepted interior splitting `E = K + V + F`: every one of the
three pieces is evaluated at the zero 48-vector.  The accepted
`shifted_zero_on_collar067` is about `shifted067`, a DIFFERENT function, and is not used. -/
theorem density_zero_on_collar079 {ζ : ℝ → Fin 24 → ℂ} {δ : ℝ} (hδ1 : δ < 1)
    (hδ : ∀ h ∈ Set.Ioo (0 : ℝ) δ, ζ h = 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) δ) :
    density067 ζ t = 0 := by
  obtain ⟨hu, hv, hud, hvd⟩ := coords_zero067 hδ ht
  have hw : wCurve061 (u067 ζ) (v067 ζ) t = 0 := by
    show cat055 (u067 ζ t) (v067 ζ t) = 0
    rw [hu, hv, cat055_zero067]
  have hwd : wCurve061 (ud067 ζ) (vd067 ζ) t = 0 := by
    show cat055 (ud067 ζ t) (vd067 ζ t) = 0
    rw [hud, hvd, cat055_zero067]
  show E061 (u067 ζ) (v067 ζ) (ud067 ζ) (vd067 ζ) t = 0
  rw [pointwise_E061 ht.1 (lt_trans ht.2 hδ1)]
  simp [K061, V061, F061, hw, hwd, sqNorm054, quad055, pair055]

/-! ## 3. The raw integral is the accepted improper energy -/

/-- **Lane C output 2.**  ASSUMING ONLY raw integrability of the raw density on `(0,1)`,
the raw Lebesgue integral over `(0,1)` is the accepted improper profile energy `Q067`.

The proof takes the accepted 070 improper limit at the EXACT filter `𝓝[<] 1` from a cutoff
`a = δ/2` inside the profile's own collar, identifies that limit with `∫ a..1` by continuity
of the primitive (the endpoint `1` is Lebesgue-null, so `hL1` already gives interval
integrability on the CLOSED interval up to null endpoints), and removes the cutoff by RAW
collar vanishing.  No shifted-to-raw integrability transfer occurs. -/
theorem raw_integral_eq_Q067_079 (vR vI : SliceCorrection) (hR : SliceCore vR)
    (hI : SliceCore vI) (r : ℝ) (hr : 0 < r) (hm : ModeOneTrace070 vR vI r)
    (hL1 : MeasureTheory.IntegrableOn
      (KWGlobal067.density067 (KWActual070.traceProfile070 vR vI r))
      (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume) :
    (∫ h in Set.Ioo (0 : ℝ) 1,
        KWGlobal067.density067 (KWActual070.traceProfile070 vR vI r) h)
      = KWGlobal067.Q067 (KWActual070.traceProfile070 vR vI r) := by
  set ζ := KWActual070.traceProfile070 vR vI r with hζ
  obtain ⟨-, -, δ, hδ0, hδ1, hδz, hlim⟩ :=
    KWActualModeOne070.actual_mode_one_improper_energy070 vR vI hR hI r hr hm
  -- the cutoff strictly inside the profile's own collar
  have ha0 : 0 < δ / 2 := by linarith
  have haδ : δ / 2 < δ := by linarith
  have ha1 : δ / 2 < 1 := lt_trans haδ hδ1
  have hamem : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨ha0, haδ⟩
  -- raw integrability on the half-open and closed pieces (endpoint 1 is null)
  have hIoo : MeasureTheory.IntegrableOn (density067 ζ) (Set.Ioo (δ / 2) 1) volume :=
    hL1.mono_set (Set.Ioo_subset_Ioo (le_of_lt ha0) le_rfl)
  have hIoc : MeasureTheory.IntegrableOn (density067 ζ) (Set.Ioc (δ / 2) 1) volume :=
    hIoo.congr_set_ae (MeasureTheory.Ioo_ae_eq_Ioc).symm
  have hII : IntervalIntegrable (density067 ζ) volume (δ / 2) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).2 hIoc
  -- the primitive is continuous up to the right endpoint
  have huIcc : Set.uIcc (δ / 2) (1 : ℝ) = Set.Icc (δ / 2) 1 := Set.uIcc_of_le ha1.le
  have hcont : ContinuousOn (fun b => ∫ t in (δ / 2)..b, density067 ζ t)
      (Set.uIcc (δ / 2) (1 : ℝ)) :=
    intervalIntegral.continuousOn_primitive_interval' hII Set.left_mem_uIcc
  have h1mem : (1 : ℝ) ∈ Set.uIcc (δ / 2) (1 : ℝ) := by
    rw [huIcc]; exact ⟨ha1.le, le_rfl⟩
  -- the left filter of the accepted 070 limit is finer than the within-filter of the primitive
  have hle : 𝓝[<] (1 : ℝ) ≤ 𝓝[Set.uIcc (δ / 2) (1 : ℝ)] (1 : ℝ) := by
    refine nhdsWithin_le_of_mem ?_
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioi (δ / 2), isOpen_Ioi, ha1, ?_⟩
    rintro t ⟨ht1, ht2⟩
    rw [huIcc]
    exact ⟨le_of_lt ht1, le_of_lt ht2⟩
  have htend : Filter.Tendsto (fun b => ∫ t in (δ / 2)..b, density067 ζ t)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ t in (δ / 2)..(1 : ℝ), density067 ζ t)) :=
    (hcont 1 h1mem).tendsto.mono_left hle
  -- uniqueness of limits against the accepted 070 improper limit
  have hQ : (∫ t in (δ / 2)..(1 : ℝ), density067 ζ t) = KWGlobal067.Q067 ζ :=
    tendsto_nhds_unique htend (hlim (δ / 2) hamem)
  -- remove the cutoff: the raw density vanishes on the collar
  have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 (δ / 2) ∪ Set.Ioo (δ / 2) 1 := by
    ext t
    constructor
    · intro ht
      rcases le_or_lt t (δ / 2) with h | h
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨h, ht.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, lt_of_le_of_lt h2 ha1⟩
      · exact ⟨lt_trans ha0 h1, h2⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (δ / 2)) (Set.Ioo (δ / 2) 1) := by
    rw [Set.disjoint_left]
    rintro t ⟨-, h2⟩ ⟨h3, -⟩
    exact absurd h3 (not_lt.2 h2)
  have hlow : MeasureTheory.IntegrableOn (density067 ζ) (Set.Ioc (0 : ℝ) (δ / 2)) volume :=
    hL1.mono_set (by rw [hsplit]; exact Set.subset_union_left)
  have hzero : (∫ t in Set.Ioc (0 : ℝ) (δ / 2), density067 ζ t) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
    intro t ht
    exact density_zero_on_collar079 hδ1 hδz ⟨ht.1, lt_of_le_of_lt ht.2 haδ⟩
  rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioo hlow hIoo, hzero,
    zero_add, MeasureTheory.setIntegral_congr_set (MeasureTheory.Ioo_ae_eq_Ioc),
    ← intervalIntegral.integral_of_le ha1.le]
  exact hQ

end KWLaneC079

end

#print axioms KWLaneC079.density_continuousOn079
#print axioms KWLaneC079.raw_integral_eq_Q067_079
