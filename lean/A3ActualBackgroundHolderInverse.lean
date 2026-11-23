import A3ActualBackgroundHolderPullback
import A3RotationPhysical
noncomputable section
namespace KWA3ActualBackgroundHolderInverse
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWA3RotationPhysical KWA3ActualBackgroundHolderGeometry
open KWA3ActualBackgroundHolderPullback KWA3HolderSpace KWA3InitialHolderData Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem inverse_collar_holder (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (K : Set BoundaryPoint) (hK : IsCompact K) (eta : ℝ) (he : eta≤1)
    (a gamma : ℝ) (hgamma : 0<gamma) (f : Point→F)
    (hf : WeightedHolderOn (heightWindow ((inverseBoundary d s) '' K) eta) a gamma f) :
    WeightedHolderOn (heightWindow K eta) a gamma
      (fun p=>f (Function.invFun (collarMap d s) p)) := by
  let T := Function.invFun (collarMap d s)
  obtain ⟨C,hC,_hval,hLip⟩ := compact_smooth_lipschitz univ (closedHeightWindow K) T
    isOpen_univ (closedHeightWindow_compact K hK) (subset_univ _)
    (hg.2.2.2.1.of_le (by simp)).contDiffOn
  have height (p : Point) : T p 3=p 3 := inverse_collarMap_height d s hg.1.surjective p
  have hmap : MapsTo T (heightWindow K eta)
      (heightWindow ((inverseBoundary d s) '' K) eta) := by
    intro p hp
    refine ⟨?_,?_,?_⟩
    · exact ⟨boundaryPoint p,hp.1,inverseBoundary_at_physical_point d s hg p⟩
    · simpa only [height] using hp.2.1
    · simpa only [height] using hp.2.2
  apply weightedHolder_comp_height _ _ T (heightWindow_height K eta he) hmap
    (fun p _=>height p) (max 1 C) (le_max_left _ _) ?_ a gamma hgamma f hf
  intro p hp q hq
  have hl := hLip p (heightWindow_subset_closed K eta he hp)
    q (heightWindow_subset_closed K eta he hq)
  have hl' : dist (T p) (T q)≤C*dist p q := by simpa only [dist_eq_norm] using hl
  exact hl'.trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) dist_nonneg)

end KWA3ActualBackgroundHolderInverse
