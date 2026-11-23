import A3HeightHolderNormalization

/-! Promotion from a raw radius-1/16 modulus to the actual radius-1/2
weighted Holder definition. The annulus uses the pointwise bound, so no
convexity or chain of points inside the patch is assumed. -/
noncomputable section
namespace KWA3HeightHolder
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace
open KWA3HeightHolderNormalization Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem scaledHolder_from_close_pairs {Ω : Set Point} (hΩ : HeightPatch Ω)
    (gamma A D : ℝ) (hgamma : 0<gamma) (hA : 0≤A)
    (f : Point → E) (hval : ∀p∈Ω, ‖f p‖≤A)
    (hclose : ∀p∈Ω, ∀q∈Ω, dist p q<p 3/16 →
      ‖f p-f q‖≤D*(dist p q/p 3)^gamma) :
    ∃ C : ℝ, 0≤C ∧ ScaledHolderBound Ω gamma C f := by
  let r : ℝ := (1/16 : ℝ)^gamma
  have hr : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  let C : ℝ := max A (max D (2*A/r))
  have hCA : A≤C := le_max_left _ _
  have hCD : D≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hCF : 2*A/r≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hA.trans hCA,?_,?_⟩
  · intro p hp
    exact (hval p hp).trans hCA
  · intro p hp q hq _
    have hy := (hΩ p hp).1
    have hx0 : 0≤dist p q/p 3 := div_nonneg dist_nonneg hy.le
    have hxpow : 0≤(dist p q/p 3)^gamma := Real.rpow_nonneg hx0 _
    by_cases hn : dist p q<p 3/16
    · exact (hclose p hp q hq hn).trans (mul_le_mul_of_nonneg_right hCD hxpow)
    · have ht : (1/16 : ℝ)≤dist p q/p 3 := (le_div_iff₀ hy).2 (by linarith)
      have htr : r≤(dist p q/p 3)^gamma := Real.rpow_le_rpow (by norm_num) ht hgamma.le
      calc
        ‖f p-f q‖ ≤ ‖f p‖+‖f q‖ := norm_sub_le _ _
        _ ≤ A+A := add_le_add (hval p hp) (hval q hq)
        _ = (2*A/r)*r := by rw [div_mul_cancel₀ _ hr.ne']; ring
        _ ≤ (2*A/r)*(dist p q/p 3)^gamma :=
          mul_le_mul_of_nonneg_left htr (div_nonneg (by positivity) hr.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right hCF hxpow

/-- Actual weighted Holder membership from raw pointwise and close-pair
estimates, for any real weight. The height normalizer is differentiated in
the imported elementary rpow lemma; it is not a supplied regularity premise. -/
theorem weightedHolder_of_raw {Ω : Set Point} (hΩ : HeightPatch Ω)
    (a gamma A B : ℝ) (hgamma : 0<gamma) (hg1 : gamma≤1)
    (hA : 0≤A) (hB : 0≤B) (f : Point → E)
    (hval : ∀p∈Ω, ‖f p‖≤A*(p 3)^a)
    (hraw : ∀p∈Ω, ∀q∈Ω, dist p q<p 3/16 →
      ‖f p-f q‖≤B*(p 3)^a*(dist p q/p 3)^gamma) :
    WeightedHolderOn Ω a gamma f := by
  obtain ⟨D,_,hdiff⟩ := normalized_close_pairs hΩ a gamma A B hgamma hg1 hA hB f hval hraw
  exact scaledHolder_from_close_pairs hΩ gamma A D hgamma hA (normalizedField a f)
    (normalized_pointwise hΩ a A f hval) hdiff

end KWA3HeightHolder
