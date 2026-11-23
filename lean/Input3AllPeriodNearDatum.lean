import Input3CompressedSourceExtension
import Input3NearPhysicalSolution
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWA3HolderSpace KWA3OrdinaryParametrix Input3Period
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace Input3WeightedDilation

noncomputable def pack : KWAlignedAugmentedSource.Value →L[ℝ] St := unpack.symm.toContinuousLinearEquiv.toContinuousLinearMap
noncomputable def nearField (χ : Point→ℝ) (f : Source) (p : Point) := pack (χ p • f p)
noncomputable def nearNorm (μ : ℝ) (χ : Point→ℝ) (f : Source) (p : Point) := pack (χ p • normalizedField (μ-1) f p)

theorem near_recover (μ : ℝ) (χ : Point→ℝ) (f : Source) {p : Point} (hp : 0<p 3) :
    (p 3)^(μ-1) • nearNorm μ χ f p=nearField χ f p := by
  rw [nearNorm,nearField,←map_smul,smul_comm,normalizedField_recover _ f p hp]

theorem near_normalized {k : ℕ} {Ω Ω' : Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (c : KWA3OrdinaryStep.OrdinaryCutoff Ω Ω' (1/3)) (hΩ : HeightPatch Ω)
    (hc : KWHremLocal363.CutoffP3 Qstar c.chi) (hb : Ω⊆Q0box k)
    {μ : ℝ} {f : Source} (hf : WeightedHolderOn Ω (μ-1) (1/3) f) :
    (∃ C : ℝ, 0≤C ∧ ScaledHolderBound halfSpace (1/3) C (nearNorm μ c.chi f)) ∧
    (∀ p∈halfSpace, p∉Q0box k → nearNorm μ c.chi f p=0) ∧
    (∀ p : Point, 1<p 3 → nearNorm μ c.chi f p=0) := by
  let G := fun p => c.chi p • normalizedField (μ-1) f p
  have hz (p : Point) (hy : 1<p 3) : G p=0 := by
    change c.chi p • _=0
    rw [c.supported p (by change 0<p 3;linarith) (fun h => (not_lt_of_ge (hΩ p h).2) hy),zero_smul]
  obtain ⟨C,hC,h⟩ := Input3NearSource.cutoff_global c hΩ hc.1 hc.2.1 hf
  have H := half_bound hC h hz
  refine ⟨⟨‖pack‖*C,mul_nonneg (norm_nonneg _) hC,?_,?_⟩,?_,?_⟩
  · intro p hp
    exact (pack.le_opNorm (G p)).trans (mul_le_mul_of_nonneg_left (H.1 p hp) (norm_nonneg _))
  · intro p hp q hq hd
    change ‖pack (G p)-pack (G q)‖≤_
    rw [←map_sub]
    exact (pack.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (H.2 p hp q hq hd) (norm_nonneg _)).trans_eq (mul_assoc ..).symm)
  · intro p hp ho;rw [nearNorm,c.supported p hp (fun h => ho (hb h)),zero_smul,map_zero]
  · intro p hp;exact (congrArg pack (hz p hp)).trans (map_zero pack)

noncomputable def originalNear (k : ℕ) (cut : ℕ→Point→ℝ) (χ : Point→ℝ) (n : ℕ) (f : Source) : MSource k :=
  extS268 k (KWReal196.cutR halfSpace χ (KWHalfA302.nearSrc cut n f))

/-- The action of the original source extension for all MPt k, including each
horizontal cut and the height faces. -/
theorem near_mask {k : ℕ} {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    {χ : Point→ℝ} (hP : KWFinal233.P1 Qstar Ω)
    (hU : KWUry188.UClauses (KWUry188.Kin Qstar) (KWUry188.Vout univ) χ)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (n : ℕ) (hb : Ω n⊆Q0box k) (f : Source) (m : MPt k) :
    originalNear k (fun j => (c j).chi) χ n f m =
      if chart k m∈Q0box k then unpack (nearField (c n).chi f (chart k m)) else 0 := by
  classical
  let p := chart k m
  change (if p∈halfSpace then (1:ℝ) • KWReal196.cutR halfSpace χ (KWHalfA302.nearSrc (fun j => (c j).chi) n f) p else 0)=_
  by_cases hh : p∈halfSpace
  · rw [if_pos hh,one_smul,KWReal196.cutR_apply _ _ _ _ hh]
    change χ p • ((c n).chi p • f p)=(if p∈Q0box k then unpack (nearField (c n).chi f p) else 0)
    by_cases h : p∈Ω n
    · rw [KWHalfA302.chi_one hP hU n h,one_smul,if_pos (hb h)]
      exact (unpack.apply_symm_apply _).symm
    · have hc := (c n).supported p hh h
      split_ifs <;> simp [nearField,pack,hc]
  · rw [if_neg hh,if_neg (show chart k m∉Q0box k from fun h => hh h.2.1)]

end Input3WeightedDilation
