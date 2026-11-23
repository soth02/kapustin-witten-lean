import Derivative516
import CompactJets516
set_option autoImplicit false
noncomputable section
namespace KWExtract520
open Filter Set KWCoordinateLaplacian KWMinimumTarget KWLimit513
open scoped Topology ContDiff

noncomputable def CompactCauchyDiagonal : Prop :=
  ∀ f : ℕ → Point → KWExtract516.Jet 0 × KWExtract516.Jet 1 × KWExtract516.Jet 2,
    (∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace →
      ∃ phi : ℕ → ℕ, StrictMono phi ∧ UniformCauchySeqOn (fun k => f (phi k)) atTop K) →
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace →
        UniformCauchySeqOn (fun k => f (phi k)) atTop K

theorem halfSpace_open : IsOpen scalarHalfSpace :=
  isOpen_lt continuous_const (continuous_snd.comp continuous_snd)

theorem map_local {E F G : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [UniformSpace F] [UniformSpace G] {S : Set E} (hS : IsOpen S)
    {f : ℕ → E → F} {g : E → F} (h : TendstoLocallyUniformlyOn f g atTop S)
    (a : F → G) (ha : UniformContinuous a) :
    TendstoLocallyUniformlyOn (fun n x => a (f n x)) (fun x => a (g x)) atTop S := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).mpr
  intro K hKS hK
  exact ha.comp_tendstoUniformlyOn ((tendstoLocallyUniformlyOn_iff_forall_isCompact hS).mp h K hKS hK)

theorem local_derivative_limit {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsOpen S) (f : ℕ → E → F) (f1 : ℕ → E → E →L[ℝ] F)
    (u : E → F) (d : E → E →L[ℝ] F)
    (hlim : TendstoLocallyUniformlyOn f1 d atTop S)
    (hder : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ U, HasFDerivAt (f n) (f1 n y) y)
    (hval : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    ∀ x ∈ S, HasFDerivAt u (d x) x := by
  intro x hx
  obtain ⟨U, hU, hd⟩ := hder x hx
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (f := f) (f' := f1)
  · simpa only [hS.nhdsWithin_eq hx] using (tendstoLocallyUniformlyOn_iff_filter.mp hlim x hx)
  · exact (hd.prod_mk hU).mono (fun p hp => hp.1 p.2 hp.2)
  · exact Filter.eventually_of_mem (hS.mem_nhds hx) hval

theorem eventual_local_derivatives (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (phi : ℕ → ℕ) (hphi : StrictMono phi) (x : Point) (hx : x ∈ scalarHalfSpace) :
    ∃ K ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ y ∈ K,
      HasFDerivAt (v (phi k)) (fderiv ℝ (v (phi k)) y) y ∧
      HasFDerivAt (fderiv ℝ (v (phi k))) (fderiv ℝ (fderiv ℝ (v (phi k))) y) y := by
  obtain ⟨K, ⟨hKn, hK⟩, hKH⟩ := (compact_basis_nhds x).mem_iff.mp (halfSpace_open.mem_nhds hx)
  obtain ⟨N, hreg, _, _⟩ := hb K hK hKH
  refine ⟨K, hKn, ?_⟩
  filter_upwards [hphi.tendsto_atTop.eventually (eventually_ge_atTop N)] with k hk
  obtain ⟨U, hU, hKU, _, hc⟩ := hreg (phi k) hk
  intro y hy
  have hyU := hKU hy
  constructor
  · exact ((hc.differentiableOn (by norm_num)) y hyU).differentiableAt (hU.mem_nhds hyU) |>.hasFDerivAt
  · have hc1 : ContDiffOn ℝ 1 (fderiv ℝ (v (phi k))) U := hc.fderiv_of_isOpen hU (by norm_num)
    exact ((hc1.differentiableOn (by norm_num)) y hyU).differentiableAt (hU.mem_nhds hyU) |>.hasFDerivAt

theorem local_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → Point → F} {g : Point → F}
    (h : TendstoLocallyUniformlyOn f g atTop scalarHalfSpace) :
    TendstoLocallyUniformlyOn (fun k => iteratedFDeriv ℝ 0 (f k))
      (iteratedFDeriv ℝ 0 g) atTop scalarHalfSpace := by
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] using
    map_local halfSpace_open h (continuousMultilinearCurryFin0 ℝ Point F).symm
      (continuousMultilinearCurryFin0 ℝ Point F).symm.isometry.uniformContinuous

theorem local_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : ℕ) {f : ℕ → Point → F} {g : Point → F}
    (h : TendstoLocallyUniformlyOn (fun k => iteratedFDeriv ℝ j (fderiv ℝ (f k)))
      (iteratedFDeriv ℝ j (fderiv ℝ g)) atTop scalarHalfSpace) :
    TendstoLocallyUniformlyOn (fun k => iteratedFDeriv ℝ (j+1) (f k))
      (iteratedFDeriv ℝ (j+1) g) atTop scalarHalfSpace := by
  have he : ∀ q : Point → F, iteratedFDeriv ℝ (j+1) q =
      fun x => (continuousMultilinearCurryRightEquiv' ℝ j Point F).symm (iteratedFDeriv ℝ j (fderiv ℝ q) x) := by
    intro q
    funext x
    exact iteratedFDeriv_succ_eq_comp_right
  simpa only [he] using
    map_local halfSpace_open h (continuousMultilinearCurryRightEquiv' ℝ j Point F).symm
      (continuousMultilinearCurryRightEquiv' ℝ j Point F).symm.isometry.uniformContinuous

theorem c2Limit_of_raw (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (phi : ℕ → ℕ) (u : Point → ℝ) (d : Point → Point →L[ℝ] ℝ)
    (dd : Point → Point →L[ℝ] (Point →L[ℝ] ℝ)) (hphi : StrictMono phi)
    (h0 : TendstoLocallyUniformlyOn (fun k => v (phi k)) u atTop scalarHalfSpace)
    (h1 : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (v (phi k))) d atTop scalarHalfSpace)
    (h2 : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (v (phi k)))) dd atTop scalarHalfSpace)
    (hc : ContinuousOn dd scalarHalfSpace) : C2Limit v phi u := by
  have hdu := local_derivative_limit halfSpace_open (fun k => v (phi k))
    (fun k => fderiv ℝ (v (phi k))) u d h1 (by
      intro x hx
      obtain ⟨K, hK, hd⟩ := eventual_local_derivatives v hb phi hphi x hx
      exact ⟨K, hK, hd.mono (fun k hk y hy => (hk y hy).1)⟩)
    (fun x hx => h0.tendsto_at hx)
  have hdd := local_derivative_limit halfSpace_open (fun k => fderiv ℝ (v (phi k)))
    (fun k => fderiv ℝ (fderiv ℝ (v (phi k)))) d dd h2 (by
      intro x hx
      obtain ⟨K, hK, hd⟩ := eventual_local_derivatives v hb phi hphi x hx
      exact ⟨K, hK, hd.mono (fun k hk y hy => (hk y hy).2)⟩)
    (fun x hx => h1.tendsto_at hx)
  have hdreg : ContDiffOn ℝ 1 d scalarHalfSpace := by
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) halfSpace_open.uniqueDiffOn).mpr
    exact ⟨by simp, dd, contDiffOn_zero.mpr hc, fun x hx => (hdd x hx).hasFDerivWithinAt⟩
  have hureg : ContDiffOn ℝ 2 u scalarHalfSpace := by
    apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 1) halfSpace_open.uniqueDiffOn).mpr
    exact ⟨by simp, d, hdreg, fun x hx => (hdu x hx).hasFDerivWithinAt⟩
  have heq1 : scalarHalfSpace.EqOn d (fderiv ℝ u) := fun x hx => (hdu x hx).fderiv.symm
  have heq2 : scalarHalfSpace.EqOn dd (fderiv ℝ (fderiv ℝ u)) := by
    intro x hx
    have he : d =ᶠ[𝓝 x] fderiv ℝ u := Filter.eventually_of_mem (halfSpace_open.mem_nhds hx) (fun y hy => heq1 hy)
    exact (hdd x hx).fderiv.symm.trans he.fderiv_eq
  refine ⟨hphi, hureg, ?_⟩
  intro j hj
  have H1 := h1.congr_right heq1
  have H2 := h2.congr_right heq2
  interval_cases j
  · exact local_zero h0
  · exact local_succ 0 (local_zero H1)
  · exact local_succ 1 (local_succ 0 (local_zero H2))

theorem limit_of_compact_cauchy {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℕ → Point → F)
    (hc : ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → UniformCauchySeqOn f atTop K) :
    ∃ u : Point → F, TendstoLocallyUniformlyOn f u atTop scalarHalfSpace := by
  have hp : ∀ x ∈ scalarHalfSpace, ∃ y : F, Tendsto (fun n => f n x) atTop (𝓝 y) := by
    intro x hx
    exact cauchySeq_tendsto_of_complete ((hc {x} isCompact_singleton (singleton_subset_iff.mpr hx)).cauchySeq (mem_singleton x))
  classical
  let u : Point → F := fun x => if hx : x ∈ scalarHalfSpace then Classical.choose (hp x hx) else 0
  refine ⟨u, (tendstoLocallyUniformlyOn_iff_forall_isCompact halfSpace_open).mpr ?_⟩
  intro K hKH hK
  apply (hc K hK hKH).tendstoUniformlyOn_of_tendsto
  intro x hx
  simpa only [u, dif_pos (hKH hx)] using Classical.choose_spec (hp x (hKH hx))

theorem second_limit_continuous (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (phi : ℕ → ℕ) (hphi : StrictMono phi)
    (dd : Point → Point →L[ℝ] (Point →L[ℝ] ℝ))
    (h2 : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (v (phi k)))) dd atTop scalarHalfSpace) :
    ContinuousOn dd scalarHalfSpace := by
  intro x hx
  obtain ⟨K, ⟨hKn, hK⟩, hKH⟩ := (compact_basis_nhds x).mem_iff.mp (halfSpace_open.mem_nhds hx)
  have hl := (tendstoLocallyUniformlyOn_iff_forall_isCompact halfSpace_open).mp h2 K hKH hK
  have hcont : ∀ᶠ k in atTop, ContinuousOn (fderiv ℝ (fderiv ℝ (v (phi k)))) K := by
    obtain ⟨N, hreg, _, _⟩ := hb K hK hKH
    filter_upwards [hphi.tendsto_atTop.eventually (eventually_ge_atTop N)] with k hk
    obtain ⟨U, hU, hKU, _, hc⟩ := hreg (phi k) hk
    have hc1 : ContDiffOn ℝ 1 (fderiv ℝ (v (phi k))) U := hc.fderiv_of_isOpen hU (by norm_num)
    exact (hc1.continuousOn_fderiv_of_isOpen hU (by norm_num)).mono hKU
  exact ((hl.continuousOn hcont).continuousAt hKn).continuousWithinAt

theorem cauchyOn_of_subtype {F : Type*} [UniformSpace F]
    (K : Set Point) (f : ℕ → Point → F) (g : K → F)
    (h : TendstoUniformly (fun n (x : K) => f n x) g atTop) :
    UniformCauchySeqOn f atTop K := by
  have hc := (tendstoUniformlyOn_univ.mpr h).uniformCauchySeqOn
  intro V hV
  filter_upwards [hc V hV] with pair hp x hx
  exact hp ⟨x, hx⟩ (mem_univ _)

theorem compact_jet_cauchy (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ scalarHalfSpace) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ UniformCauchySeqOn
      (fun k => KWExtract516.jetTriple (v (phi k))) atTop K := by
  obtain ⟨phi, hphi, g, _, hg⟩ := KWExtract516.compact_three_jets v hb K hK hKH
  exact ⟨phi, hphi, cauchyOn_of_subtype K _ g hg⟩

noncomputable def decode0 (q : KWExtract516.Jet 0 × KWExtract516.Jet 1 × KWExtract516.Jet 2) : ℝ :=
  continuousMultilinearCurryFin0 ℝ Point ℝ q.1
noncomputable def decode1 (q : KWExtract516.Jet 0 × KWExtract516.Jet 1 × KWExtract516.Jet 2) : Point →L[ℝ] ℝ :=
  continuousMultilinearCurryFin1 ℝ Point ℝ q.2.1
noncomputable def decode2 (q : KWExtract516.Jet 0 × KWExtract516.Jet 1 × KWExtract516.Jet 2) : Point →L[ℝ] (Point →L[ℝ] ℝ) :=
  continuousMultilinearCurryFin1 ℝ Point (Point →L[ℝ] ℝ)
    (continuousMultilinearCurryRightEquiv' ℝ 1 Point ℝ q.2.2)

theorem decode0_jet (v : Point → ℝ) (x : Point) : decode0 (KWExtract516.jetTriple v x) = v x := by
  simp [decode0, KWExtract516.jetTriple, iteratedFDeriv_zero_eq_comp]
theorem curry1_jet {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Point → F) (x : Point) :
    continuousMultilinearCurryFin1 ℝ Point F (iteratedFDeriv ℝ 1 v x) = fderiv ℝ v x := by
  apply ContinuousLinearMap.ext
  intro y
  rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simp only [Fin.snoc_zero]

theorem decode1_jet (v : Point → ℝ) (x : Point) : decode1 (KWExtract516.jetTriple v x) = fderiv ℝ v x :=
  curry1_jet v x

theorem decode2_jet (v : Point → ℝ) (x : Point) : decode2 (KWExtract516.jetTriple v x) = fderiv ℝ (fderiv ℝ v) x := by
  unfold decode2 KWExtract516.jetTriple
  rw [show iteratedFDeriv ℝ 2 v x = (continuousMultilinearCurryRightEquiv' ℝ 1 Point ℝ).symm
    (iteratedFDeriv ℝ 1 (fderiv ℝ v) x) from iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  exact curry1_jet (fderiv ℝ v) x

theorem decode0_uniform : UniformContinuous decode0 :=
  (continuousMultilinearCurryFin0 ℝ Point ℝ).isometry.uniformContinuous.comp uniformContinuous_fst
theorem decode1_uniform : UniformContinuous decode1 :=
  (continuousMultilinearCurryFin1 ℝ Point ℝ).isometry.uniformContinuous.comp
    (uniformContinuous_fst.comp uniformContinuous_snd)
theorem decode2_uniform : UniformContinuous decode2 :=
  (continuousMultilinearCurryFin1 ℝ Point (Point →L[ℝ] ℝ)).isometry.uniformContinuous.comp
    ((continuousMultilinearCurryRightEquiv' ℝ 1 Point ℝ).isometry.uniformContinuous.comp
      (uniformContinuous_snd.comp uniformContinuous_snd))

theorem c2Extraction (hdiag : CompactCauchyDiagonal) : C2Extraction := by
  intro v hb
  obtain ⟨phi, hphi, hC⟩ := hdiag (fun k => KWExtract516.jetTriple (v k)) (compact_jet_cauchy v hb)
  have he1 : ∀ w : Point → ℝ, decode1 ∘ KWExtract516.jetTriple w = fderiv ℝ w :=
    fun w => funext (decode1_jet w)
  have he2 : ∀ w : Point → ℝ, decode2 ∘ KWExtract516.jetTriple w = fderiv ℝ (fderiv ℝ w) :=
    fun w => funext (decode2_jet w)
  have hC0 : ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → UniformCauchySeqOn (fun k => v (phi k)) atTop K := by
    intro K hK hKH
    simpa only [Function.comp_apply, decode0_jet] using decode0_uniform.comp_uniformCauchySeqOn (hC K hK hKH)
  have hC1 : ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → UniformCauchySeqOn (fun k => fderiv ℝ (v (phi k))) atTop K := by
    intro K hK hKH
    simpa only [he1] using decode1_uniform.comp_uniformCauchySeqOn (hC K hK hKH)
  have hC2 : ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → UniformCauchySeqOn (fun k => fderiv ℝ (fderiv ℝ (v (phi k)))) atTop K := by
    intro K hK hKH
    simpa only [he2] using decode2_uniform.comp_uniformCauchySeqOn (hC K hK hKH)
  obtain ⟨u, h0⟩ := limit_of_compact_cauchy (fun k => v (phi k)) hC0
  obtain ⟨d, h1⟩ := limit_of_compact_cauchy (fun k => fderiv ℝ (v (phi k))) hC1
  obtain ⟨dd, h2⟩ := limit_of_compact_cauchy (fun k => fderiv ℝ (fderiv ℝ (v (phi k)))) hC2
  exact ⟨phi, u, c2Limit_of_raw v hb phi u d dd hphi h0 h1 h2 (second_limit_continuous v hb phi hphi dd h2)⟩

end KWExtract520
