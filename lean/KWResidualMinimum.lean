import KWPhysicalResidualStability
import KWThreeInputsUnconditional

noncomputable section
open Set KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWRegularityImports KWA3InverseInterface KWA3BaseInverseConsumer KWA3MinimumTargetAssembly
namespace KWNonlinearStability

/-- The zero residual fiber is the original physical competitor class. -/
theorem unique_of_stability (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : Amplitude, amplitudeSize s < ρ → Unique d r s := by
  obtain ⟨_,_,r,hr,ρ,hρ,st⟩ := physical d hd hs
  refine ⟨r,hr,ρ,hρ,fun s h u v hu hv => ?_⟩
  apply ((st s h).2 u v hu.1 hv.1 hu.2.2.2 hv.2.2.2).2.2
  intro p hp
  have zu := (KWAlignedAugmentedSource.augmented_zero_iff (approximation d s) u p).mpr
    ⟨hu.2.2.1 p hp,hu.2.1 p hp⟩
  exact zu.trans ((KWAlignedAugmentedSource.augmented_zero_iff (approximation d s) v p).mpr
    ⟨hv.2.2.1 p hp,hv.2.1 p hp⟩).symm

/-- The unchanged minimum target, using the quantitative inverse estimate for
its uniqueness clause and the original three-input existence argument. -/
theorem minimum_target (d : Data) : MinimumKWTarget d := by
  intro hd hs
  obtain ⟨C₀,hC₀,core⟩ := Input1Unconditional.core_lower_bound d hd hs
  have sch := KWActualScalarSchauder.actual_classical_scalar_schauder
  let hI := KWScalarUpgradePackage.packaged_scalar_seven_fourths d hs sch
    (KWKnotJetAssembly.actual_knots_estimate d hd.1 hs sch)
  let ν := selectedWeight (7/4) C₀
  obtain ⟨hn,hq,hgap,hsmall⟩ := selected_weight_bounds (7/4) C₀ (by norm_num) hC₀
  have inv : INV d hI.base.smooth 0 C₀ := ⟨hC₀,core,Input2Unconditional.static_zero_annihilator d hd hs⟩
  have winv := KWA3WeightInverse.INV_from_zero d hI.base.smooth ν C₀ inv hsmall
  obtain ⟨M,hM,rw,hrw,weak⟩ := KWA3WeakExistence.conditional_weak_solution
    d hd (7/4) ν (2*C₀) hI hn.le (by norm_num) (by norm_num) hgap winv
  have grad := KWScalarGradientDischarge.scaledScalarGradient_of_schauder d hs.1 hs.2.1 hs.2.2.1 sch
  obtain ⟨rb,hrb,good⟩ := KWA3BranchGood.branch_good_from_named_inputs d hd (7/4) ν hI hn hq
    (by norm_num) (by norm_num) hgap KWActualLocalC0.actual_classical_local_c0 grad
    KWActualLinearHolder.actual_classical_linear_holder sch
    (KWActualInteriorSmoothing.actual_small_interior_smoothing d hd hs ν hn.le)
    (Input3OrdinaryCalculusComplete.ordinary_calculus ν) M hM
  obtain ⟨r,hr,ru,hru,uniq⟩ := unique_of_stability d hd hs
  let C := (2+ν)*M
  have hC : 0 ≤ C := mul_nonneg (by dsimp [ν]; linarith) hM
  let ρ := min rw (min rb (min ru (r/(C+1))))
  have hρ : 0 < ρ := lt_min hrw (lt_min hrb (lt_min hru (div_pos hr (by linarith))))
  have hb : ρ ≤ rw ∧ ρ ≤ rb ∧ ρ ≤ ru ∧ ρ ≤ r/(C+1) :=
    (le_min_iff.mp (le_refl ρ)).imp_right fun h => (le_min_iff.mp h).imp_right le_min_iff.mp
  obtain ⟨bw,bb,bu,safe⟩ := hb
  refine ⟨ν,hn,hq,C,hC,ρ,hρ,r,hr,radius_safeguard C r ρ hC hρ.le safe,?_⟩
  intro s small
  obtain ⟨hg,X,hsol,hX⟩ := weak s (small.le.trans bw)
  exact ⟨hg,good s (small.trans_le bb) X hsol hX,uniq s (small.trans_le bu)⟩

end KWNonlinearStability
