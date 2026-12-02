import KWFixedProfiles

noncomputable section
open scoped ContDiff
open Set KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWTargetBoundary KWA3EuclideanCoordinates KWA3BoundaryDecayControl
open KWRegularityImports KWA3InverseInterface KWA3BaseInverseConsumer KWA3MinimumTargetAssembly
open KWAlignedAugmentedSource KWA3PhysicalWeakField KWA3HolderSpace KWA3RotationPhysical

namespace KWBoundaryComparison

/-- Physical Euclidean norm of the difference of the two actual field pairs. -/
def remainderNorm (d : Data) (s : Amplitude) (v : Correction) (p : Point) : ℝ :=
  ‖euclideanState (correctionValue (addCorrection (approximation d s) v) p -
    correctionValue (approximation d s) p)‖

private theorem remainder_eq (d : Data) (s : Amplitude) (v : Correction) (p : Point) :
    remainderNorm d s v p = ‖euclideanState (correctionValue v p)‖ := by
  unfold remainderNorm
  have h : correctionValue (addCorrection (approximation d s) v) p =
      correctionValue (approximation d s) p + correctionValue v p := rfl
  rw [h, add_sub_cancel_left]

/-- The radius and constant work at every angle of the open hemisphere. -/
def KnotRemainder (d : Data) (s : Amplitude) (v : Correction) (ν : ℝ) : Prop :=
  ∀ j : Fin 2, ∀ l u : ℝ, l ≤ u → ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ R : ℝ, 0 < R → R < δ → ∀ q ∈ Icc l u ×ˢ hemisphere,
      remainderNorm d s v (fermiExtension d s j (knotPoint d j R q)) ≤
        C * R ^ (ν - 1) * (q.2 2) ^ (ν - 1)

theorem of_height_control (d : Data) (hd : ValidData d) (s : Amplitude)
    (v : Correction) (ν : ℝ) (hν : 0 ≤ ν) (control : CompactHeightControl v ν) :
    KnotRemainder d s v ν := by
  intro j l u _
  obtain ⟨K, hK, window⟩ := KWA3BoundaryDecayKnotGeometry.knot_physical_window d hd s j l u
  obtain ⟨C, hC, η, hη, bound⟩ := control K hK
  refine ⟨C, hC, min 1 η, lt_min zero_lt_one hη, ?_⟩
  intro R hR hδ q hq
  let p := fermiExtension d s j (knotPoint d j R q)
  have hb : 0 < q.2 2 := hq.2.2
  have hy : 0 < p 3 := mul_pos hR hb
  have he : p 3 = R * q.2 2 := rfl
  have hb1 := (abs_le.mp (KWA3BoundaryDecayKnotGeometry.hemisphere_component_bound _ hq.2 2)).2
  have hyR : p 3 ≤ R := he.le.trans (mul_le_of_le_one_right hR.le hb1)
  have hp := bound p hy (window R hR (hδ.le.trans (min_le_left _ _)) q hq)
    (hyR.trans_lt (hδ.trans_le (min_le_right _ _)))
  have hx := hp.trans (mul_le_mul_of_nonneg_left
    (KWA3HolderCompactBounds.weight_le_height_power ν (p 3) hν hy) hC)
  rw [remainder_eq]
  change ‖euclideanState (correctionValue v p)‖ ≤ _
  calc
    _ ≤ C * (p 3)^ν / p 3 := (le_div_iff₀ hy).mpr (by simpa [mul_comm] using hx)
    _ = C * (p 3)^(ν - 1) := by rw [Real.rpow_sub_one hy.ne']; ring
    _ = _ := by rw [he, Real.mul_rpow hR.le hb.le, mul_assoc]

/-- Retain the compact-window estimate on the same representative that supplies all
five minimum-target limits. No boundary regularity premise is supplied by the caller. -/
private theorem smooth_branch (d : Data) (hd : ValidData d) (hs : ScalarData d)
    (hI : KWPackagedScalarImport.I0 d (7/4)) {ν M : ℝ} (hn : 0 < ν) (hq : ν < 1/4)
    (hgap : 3/2 + ν < 7/4) (hM : 0 ≤ M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : Amplitude, amplitudeSize s < ρ →
      ∀ X : EnergyCarrier ν, WeakSolution d ν s X → ‖X‖ ≤ M * amplitudeSize s →
        ∃ v : Correction, Good d ν ((2+ν)*M) s v ∧ CompactHeightControl v ν := by
  have sch := KWActualScalarSchauder.actual_classical_scalar_schauder
  have c0 := KWActualLocalC0.actual_classical_local_c0
  have grad := KWScalarGradientDischarge.scaledScalarGradient_of_schauder d hs.1 hs.2.1 hs.2.2.1 sch
  obtain ⟨re,hre,entry⟩ := KWA3OrdinaryFiniteCover.small_weak_initial_holder_all_compact
    d hd (7/4) ν hI hn (by norm_num) (by norm_num) hgap M hM c0 grad
    KWActualLinearHolder.actual_classical_linear_holder
  obtain ⟨ro,hro,ordinary⟩ := KWA3OrdinaryTraceAssembly.small_initial_holder_to_ordinary_trace
    d hd (7/4) ν hI hn hq (by norm_num) (by norm_num) hgap sch
    (Input3OrdinaryCalculusComplete.ordinary_calculus ν)
  obtain ⟨rg,hrg,good⟩ := KWA3DirectGood.small_actual_good_of_same_representative d hd hI.base
  obtain ⟨rs,hrs,smooth⟩ := KWActualInteriorSmoothing.actual_small_interior_smoothing d hd hs ν hn.le
  obtain ⟨rh,hrh,height⟩ := KWA3QuantitativeHeightEntry.small_actual_compact_height_control
    d hd (7/4) hI (by norm_num) (by norm_num) ν hn (by linarith) M hM c0
  refine ⟨min re (min ro (min rg (min rs rh))), by simp [lt_min_iff, hre, hro, hrg, hrs, hrh], ?_⟩
  intro s h X hX hnorm
  simp only [lt_min_iff] at h
  obtain ⟨v, real, rep, gauge, eqs, o1, k1, e1, holder⟩ :=
    entry s h.1 (smooth s h.2.2.2.1) X hX hnorm
  have rows : EqOn (augmentedSource (approximation d s) v) 0 halfSpace :=
    fun p hp => (augmented_zero_iff _ _ p).mpr ⟨eqs p hp, gauge p hp⟩
  have finite : FiniteEnergy (alignedCorrection d s v) :=
    ((le_self_add.trans real.2.2.2.2)).trans_lt ENNReal.ofReal_lt_top
  have trace := ordinary s h.2.1 v real.1 finite rows (fun K hK ho => by
    obtain ⟨η, hη, h1, _, normalized⟩ := holder K hK ho
    exact ⟨η, hη, h1, normalized⟩)
  exact ⟨v, (good s h.2.2.1 ν M hn.le hM X v real rep hnorm gauge eqs o1 k1 e1 trace).2,
    height s h.2.2.2.2 X hnorm v real.1 rep rows⟩

/-- Mixed radial/angular bound for actual small-amplitude solutions for any two fixed
smooth compactly supported profiles. The same correction realizes the KW minimum. -/
theorem fixed_profiles (b : Fin 2 → ℝ → ℝ)
    (hb : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (b j) ∧ HasCompactSupport (b j)) :
    let d := KWFixedProfiles.datum b
    ∃ ν : ℝ, 0 < ν ∧ ν < 1/4 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧
    ∃ r : ℝ, 0 < r ∧ C*ρ ≤ r ∧ ∀ s : Amplitude, amplitudeSize s < ρ →
      ValidGeometry d s ∧ Unique d r s ∧ ∃ v : Correction,
        Good d ν C s v ∧ CompactHeightControl v ν ∧ KnotRemainder d s v ν := by
  let d := KWFixedProfiles.datum b
  obtain ⟨ha, hr₁, hr₂, hsep, hY, _, hrest⟩ :=
    KWDataExist212.withScalar_valid KWReferenceCurvature.scalar
  have hd : ValidData d := ⟨ha, hr₁, hr₂, hsep, hY, hb, hrest⟩
  have hs : ScalarData d := KWReferenceCurvature.scalar_data
  obtain ⟨C₀,hC₀,core⟩ := Input1Unconditional.core_lower_bound d hd hs
  have sch := KWActualScalarSchauder.actual_classical_scalar_schauder
  let hI := KWScalarUpgradePackage.packaged_scalar_seven_fourths d hs sch
    (KWKnotJetAssembly.actual_knots_estimate d hd.1 hs sch)
  let ν := selectedWeight (7/4) C₀
  obtain ⟨hn,hq,hgap,hsmall⟩ := selected_weight_bounds (7/4) C₀ (by norm_num) hC₀
  have inv : INV d hI.base.smooth 0 C₀ := ⟨hC₀, core,
    KWAdjointCurvature.annihilator_of_acceleration d hs.1 (KWAdjointCurvature.physical_acceleration d hd hs)⟩
  have winv := KWA3WeightInverse.INV_from_zero d hI.base.smooth ν C₀ inv hsmall
  obtain ⟨M,hM,rw,hrw,weak⟩ := KWA3WeakExistence.conditional_weak_solution
    d hd (7/4) ν (2*C₀) hI hn.le (by norm_num) (by norm_num) hgap winv
  obtain ⟨rb,hrb,branch⟩ := smooth_branch d hd hs hI hn hq hgap hM
  obtain ⟨r,hr,ru,hru,uniq⟩ := KWNonlinearStability.unique_of_stability d hd hs
  let C := (2+ν)*M
  have hC : 0 ≤ C := mul_nonneg (by dsimp [ν]; linarith) hM
  let ρ := min rw (min rb (min ru (r/(C+1))))
  have hρ : 0 < ρ := lt_min hrw (lt_min hrb (lt_min hru (div_pos hr (by linarith))))
  have budget := radius_safeguard C r ρ hC hρ.le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ν,hn,hq,C,hC,ρ,hρ,r,hr,budget,?_⟩
  intro s h
  change amplitudeSize s < min rw (min rb (min ru (r/(C+1)))) at h
  simp only [lt_min_iff] at h
  obtain ⟨geo,X,hX,hXM⟩ := weak s h.1.le
  obtain ⟨v,good,height⟩ := branch s h.2.1 X hX hXM
  exact ⟨geo,uniq s h.2.2.1,v,good,height,of_height_control d hd s v ν hn.le height⟩

end KWBoundaryComparison
