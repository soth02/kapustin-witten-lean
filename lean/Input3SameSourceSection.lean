import Input3CutCarrierAddition
open Set KWTargetPerturbation KWA3OrdinaryParametrix KWA3HolderSpace KWMW268 KWMW272
open KWOneSided419 KWCut443 KWL0321 HordSameMapAlgebra869
set_option autoImplicit false
noncomputable section
namespace Input3SameSource

/-- A returned state differs from any energy preimage by an actual energy-kernel
element. Both the raw forcing equality and the sign of the physical residual are explicit. -/
theorem kernel_difference {k : ℕ} {lam : ℝ} {G : MSource k →ₗ[ℝ] MState k}
    (hMW : MWClause1 k G lam) {s : MSource k} {z : MState k}
    (hz : z∈XlamS1 k lam) (he : PhysLm0 k z=s) :
    G s-z∈KsetS1 k (PhysLm0 k) lam ∧ PhysLm0 k (G s)=s ∧ G s=z+(G s-z) := by
  have h := hMW z hz
  rw [R1m_D268_apply,he] at h
  have hx : z-G s ∈ kernelSubmodule k lam := by
    change z-G s ∈ (kernelSubmodule k lam : Set (MState k))
    rw [kernelSubmodule_coe];exact h
  have hn := (kernelSubmodule k lam).neg_mem hx
  have hg : G s-z∈KsetS1 k (PhysLm0 k) lam := by
    rw [←kernelSubmodule_coe];simpa only [neg_sub] using hn
  refine ⟨hg,?_,by abel⟩
  have hy := hg.2
  rw [map_sub,he,sub_eq_zero] at hy
  exact hy

theorem selected_cut {k : ℕ} {lam μ : ℝ} {G : MSource k →ₗ[ℝ] MState k}
    (hMW : MWClause1 k G lam) (hreg : CutReg k lam) (hμ : lam<μ) (h1 : μ<1)
    {s : MSource k} {z : MState k} (hz : z∈XlamS1 k lam) (he : PhysLm0 k z=s)
    (hcut : z∈HmuS1cut k μ) : G s∈HmuS1cut k μ := by
  obtain ⟨h,_,hs⟩ := kernel_difference hMW hz he
  exact hs.symm ▸ cut_add hcut (hreg μ hμ h1 h)

theorem selected_local {k : ℕ} {lam μ : ℝ} {G : MSource k →ₗ[ℝ] MState k}
    (hMW : MWClause1 k G lam) (hreg : CutReg k lam) (hμ : lam<μ) (h1 : μ<1)
    {Ω : Set Point} (hΩ : HeightPatch Ω) (hb : Ω ⊆ Q0box k)
    {s : MSource k} {z : MState k} (hz : z∈XlamS1 k lam) (he : PhysLm0 k z=s)
    (hloc : WeightedHolderOn Ω μ (1/3) (T268 k z)) :
    WeightedHolderOn Ω μ (1/3) (T268 k (G s)) := by
  obtain ⟨h,_,hs⟩ := kernel_difference hMW hz he
  have hR := hmuS1cut_weightedHolder hΩ hb (hreg μ hμ h1 h)
  have ha := weightedHolder_add hloc hR
  have hE := congrArg (T268 k) hs
  rw [map_add] at hE
  exact hE.symm ▸ ha

/-- Direct adapter for the two 443 forcing domains. The remote preimage only needs
Hölder regularity on the smaller patch. The original unprimed correction-extension
row remains explicit, independently of the one-sided energy membership of preimages. -/
theorem leaves_of_preimages {k N : ℕ} {nu : ℝ} {Ω : ℕ → Set Point}
    {Qstar : Set KWTargetApproximation.BoundaryPoint} {G : MSource k →ₗ[ℝ] MState k}
    (cut : ℕ → Point → ℝ) (hP : KWFinal233.P1 Qstar Ω) (hnest : ∀ n, Ω (n+1) ⊆ Ω n)
    (hb : ∀ n<N, Ω n ⊆ Q0box k)
    (hMW : MWClause1 k G (-1+nu/2)) (hreg : CutReg k (-1+nu/2))
    (hcorr : ∀ n<N, ∀ w : Correction, OrdinaryDomainData (Ω n) (-1+nu/2) w →
      ext268 k (KWReal196.cutR halfSpace (fun _ => (1:ℝ)) (correctionValue w)) ∈ Xlam k (-1+nu/2))
    (hnear : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      ∀ n<N, ∀ μ : ℝ, -1+nu/2<μ → μ<1 → ∀ f : Source, SupportedInHalfSpace (Ω n) f →
      WeightedHolderOn (Ω n) (μ-1) (1/3) f → ∃ z∈XlamS1 k (-1+nu/2),
        PhysLm0 k z=extS268 k (KWReal196.cutR halfSpace χ (KWHalfA302.nearSrc cut n f)) ∧ z∈HmuS1cut k μ)
    (hremote : ∀ χ, KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ →
      ∀ n<N, ∀ μ : ℝ, -1+nu/2<μ → μ<1 → ∀ f : Source, SupportedInHalfSpace (Ω n) f →
      WeightedHolderOn (Ω n) (μ-1) (1/3) f → ∃ z∈XlamS1 k (-1+nu/2),
        PhysLm0 k z=extS268 k (KWReal196.cutR halfSpace χ (fun p => KWSplit310.remCut cut n p • f p)) ∧
        WeightedHolderOn (Ω (n+1)) μ (1/3) (T268 k z)) :
    LeavesCut nu Qstar Ω N k G cut := by
  refine ⟨hMW,hcorr,?_,?_⟩
  · intro χ hχ n hn μ hμ h1 f hS hF
    obtain ⟨z,hz,he,hc⟩ := hnear χ hχ n hn μ hμ h1 f hS hF
    exact selected_cut hMW hreg hμ h1 hz he hc
  · intro χ hχ n hn μ hμ h1 f hS hF
    obtain ⟨z,hz,he,hc⟩ := hremote χ hχ n hn μ hμ h1 f hS hF
    exact selected_local hMW hreg hμ h1 (hP (n+1)).1 ((hnest n).trans (hb n hn)) hz he hc

end Input3SameSource
