import Input3RemoteInteriorHalf
open Set KWTargetPerturbation KWA3HolderSpace KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWL0321 KWCut443
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFlag

theorem compact_above {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (hQ : IsCompact Qstar) (hP : KWFinal233.P1 Qstar Ω) (n : ℕ) {a : ℝ} (ha : 0<a) :
    IsCompact (Ω n ∩ {p | a≤p 3}) := by
  let X := (halfSpace \ Ω n)ᶜ ∩ {p : Point | a≤p 3}
  have hc : IsClosed X := (hP n).2.1.isClosed_compl.inter (isClosed_le continuous_const (continuous_apply (3:Fin 4)))
  have eq : Ω n ∩ {p | a≤p 3}=X := by
    ext p
    change (p∈Ω n ∧ a≤p 3) ↔ (¬(p∈halfSpace ∧ p∉Ω n)) ∧ a≤p 3
    constructor
    · exact fun h => ⟨fun a => a.2 h.1,h.2⟩
    · rintro ⟨h,hy⟩
      exact ⟨by_contra fun hn => h ⟨ha.trans_le hy,hn⟩,hy⟩
  apply (KWUry188.isCompact_Kin Qstar hQ).of_isClosed_subset (eq ▸ hc)
  intro p hp
  rw [KWUry188Review.seam_Kin]
  exact ⟨(hP n).2.2 p hp.1,((hP n).1 p hp.1).1.le,((hP n).1 p hp.1).2⟩

/-- Transition across the two height bands uses the actual asymmetric
half-height restriction, measured at the first argument only. -/
theorem height_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}
    {Ω : Set Point} {a μ : ℝ} (ha : 0<a) (hΩ : HeightPatch Ω)
    (hL : WeightedHolderOn (Ω ∩ {p | p 3<a}) μ (1/3) f)
    (hH : WeightedHolderOn (Ω ∩ {p | a/4≤p 3}) μ (1/3) f) : WeightedHolderOn Ω μ (1/3) f := by
  obtain ⟨B,hB,hv,hd⟩ := hL
  obtain ⟨C,hC,hv',hd'⟩ := hH
  refine ⟨max B C,hB.trans (le_max_left ..),?_,?_⟩
  · intro p hp
    by_cases h : p 3<a
    · exact (hv p ⟨hp,h⟩).trans (le_max_left ..)
    · exact (hv' p ⟨hp,by change a/4≤p 3;linarith⟩).trans (le_max_right ..)
  · intro p hp q hq H
    have e : |p 3-q 3|≤dist p q := by
      simpa only [dist_eq_norm,Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (p-q) (3:Fin 4)
    obtain ⟨e1,e2⟩ := abs_le.mp e
    have hpow := Real.rpow_nonneg (div_nonneg (dist_nonneg : 0≤dist p q) (hΩ p hp).1.le) (1/3:ℝ)
    by_cases h : p 3<a/2
    · apply (hd p ⟨hp,by change p 3<a;linarith⟩ q ⟨hq,by change q 3<a;linarith⟩ H).trans
      exact mul_le_mul_of_nonneg_right (le_max_left ..) hpow
    · apply (hd' p ⟨hp,by change a/4≤p 3;linarith⟩ q ⟨hq,by change a/4≤q 3;linarith⟩ H).trans
      exact mul_le_mul_of_nonneg_right (le_max_right ..) hpow

/-- The only quantitative input left after the actual local elliptic equation
and compact positive-height regularity is an estimate on some bottom strip.
The thickness may depend on every argument, including the energy state. -/
theorem floor_halfAt (hIR : ImpCutRegStatements773.InteriorRegularity4)
    {k N : ℕ} {lam : ℝ} (hlam : lam≤ -(1/2:ℝ)) {Ω : ℕ → Set Point}
    {Qstar : Set KWTargetApproximation.BoundaryPoint} (hQ : IsCompact Qstar) (hP : KWFinal233.P1 Qstar Ω)
    (hnest : ∀ n, Ω (n+1) ⊆ Ω n)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (hc : ∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi) (hb : ∀ n<N, Ω n⊆Q0box k)
    (hfloor : ∀ n<N, ∀ μ : ℝ, lam<μ → μ<1 → ∀ z∈XlamS1 k lam,
      Vanishes k (Ω (n+1)) (PhysLm0 k z) → ∃ a : ℝ, 0<a ∧
      WeightedHolderOn (Ω (n+1) ∩ {p | p 3<a}) μ (1/3) (T268 k z)) :
    ∃ H : MSource k →ₗ[ℝ] MState k, MWClause1 k H lam ∧ (∀ s, H s∈XlamS1 k lam) ∧
      (∀ x : Input3Period.X k, H (Input3Period.IF k (Input3Period.L k x))=Input3Period.IX k x) ∧
      (∀ s∈energyRange k lam, PhysLm0 k (H s)=s) ∧
      ∀ χ, KWFinal233.HalfAt lam Ω N (KWHalfB303.Brem k (PhysLm0 k) H χ
        (KWSplit310.remCut (fun j x => flatten ((c j).chi x)))) := by
  apply halfAt_of_germ hlam hnest c hc hb
  intro n hn μ hμ h1 z hz hV
  obtain ⟨a,ha,hL⟩ := hfloor n hn μ hμ h1 z hz hV
  apply height_glue ha (hP (n+1)).1 hL
  exact interior_gain hIR (c n) (hc n) (hb n hn) (hnest n)
    (compact_above hQ hP (n+1) (by linarith : 0<a/4)) inter_subset_left hz hV μ

end Input3RemoteFlag
