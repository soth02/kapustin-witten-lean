import A3ActualSourceHolderConnection
import A3ActualBackgroundHolderAlgebra

noncomputable section
namespace KWA3ActualSourceHolderGeometry
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWActualSourceTransport KWActualLeadingSource KWActualRemainderJets
open KWOrdinaryFrameFields KWActualFrameDerivative KWOrdinaryGeometryRegularity
open KWOrdinaryLeadingCancellation
open KWA3HolderSpace KWA3InitialHolderData KWA3ActualSourceHolderPolynomial
open KWA3ActualBackgroundHolderGeometry Set
open KWA3ActualBackgroundHolderAlgebra (weightedHolder_sum weightedHolder_smul)
open scoped ContDiff

private theorem spin_smooth (d : Data) (s : Amplitude)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) (coefficients d s)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (actualSpin d s) := by
  have hh := hc.snd
  have he (a b i:Fin 3) := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hh a) b) i
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro k
  fin_cases k <;> first | exact he 2 1 i | exact he 0 2 i | exact he 1 0 i

private theorem omega_smooth (a b i:Fin 4) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun k:Fin 3→Vec=>KWOrdinaryLeadingCancellation.omega k a b i) := by
  have hk (i j : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun k : Fin 3→Vec=>k i j) :=
    contDiff_pi.mp (contDiff_apply ℝ Vec i) j
  fin_cases a <;> fin_cases b <;> fin_cases i <;>
    simp [KWOrdinaryLeadingCancellation.omega,extendSpin,Matrix.vecHead,Matrix.vecTail]
  all_goals first | exact contDiff_const | exact hk _ _ | exact (hk _ _).neg

private theorem structure_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) frameStructure := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro a
  exact (omega_smooth a j i).sub (omega_smooth a i j)

private theorem divergences_smooth :
    ContDiff ℝ (∞ : WithTop ℕ∞) KWOrdinaryLeadingCancellation.divergences := by
  apply contDiff_pi.mpr
  intro i
  exact ContDiff.sum (fun j _=>omega_smooth j i j)

/-- Actual frame structure and divergence coefficients are uniformly Holder
on any fixed compact window. They come from one smooth constructed frame. -/
theorem frame_structure_holder (d : Data) (s : Amplitude)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) (coefficients d s))
    (K : Set BoundaryPoint) (hK : IsCompact K) (eta : ℝ) (he : eta≤1) :
    WeightedHolderOn (heightWindow K eta) 0 (1/3) (fun p=>frameStructure (actualSpin d s p)) ∧
    WeightedHolderOn (heightWindow K eta) 0 (1/3) (fun p=>divergences (actualSpin d s p)) := by
  have hs := spin_smooth d s hc
  have hcoef {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Point→E) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
      WeightedHolderOn (heightWindow K eta) 0 (1/3) f :=
    compact_coefficient_holder Set.univ (closedHeightWindow K) (heightWindow K eta) f
      isOpen_univ (closedHeightWindow_compact K hK) (subset_univ _) (hf.of_le (by norm_num)).contDiffOn
      (heightWindow_subset_closed K eta he) (heightWindow_height K eta he) (1/3) (by norm_num) (by norm_num)
  constructor
  · exact hcoef _ (structure_smooth.comp hs)
  · exact hcoef (E := Fin 4→ℝ) _ (divergences_smooth.comp hs)

/-- Smooth actual frame directions act on the canonical coordinate jets;
no arbitrary derivative realization or nonlinear source covariance enters. -/
theorem higgs_directional_holder (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (s : Amplitude) (hg : ValidGeometry d s) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) (eta beta : ℝ) (he : eta≤1)
    (hj : WeightedHolderOn (heightWindow K eta) (beta-2) (1/3) (higgsRemainderJet d)) :
    WeightedHolderOn (heightWindow K eta) (beta-2) (1/3)
      (directionalJets d s (higgsRemainder d)) := by
  have hΩ := heightWindow_height K eta he
  have hdir : WeightedHolderOn (heightWindow K eta) 0 (1/3) (frameDirection d s) :=
    compact_coefficient_holder Set.univ (closedHeightWindow K) (heightWindow K eta) _
      isOpen_univ (closedHeightWindow_compact K hK) (subset_univ _)
      ((frame_direction_smooth d hd s hg).of_le (by norm_num)).contDiffOn
      (heightWindow_subset_closed K eta he) hΩ (1/3) (by norm_num) (by norm_num)
  apply weightedHolder_pi hΩ
  intro i
  have hsum := weightedHolder_sum Finset.univ
    (fun axis:Fin 4=>fun p=>frameDirection d s p i axis • higgsRemainderJet d p axis)
    (fun axis _=>weightedHolder_smul hΩ
      (weightedHolder_linear (ContinuousLinearMap.proj axis)
        (weightedHolder_linear (ContinuousLinearMap.proj i) hdir))
      (weightedHolder_linear (ContinuousLinearMap.proj axis) hj))
  simp only [zero_add] at hsum
  apply weightedHolder_congr _ hsum
  intro p hp
  simpa using (remainder_directional_jets d hs s p hp.2.1 (ho hp.1) i).symm

end KWA3ActualSourceHolderGeometry




