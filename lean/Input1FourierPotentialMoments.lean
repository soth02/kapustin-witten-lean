import Input1LocalizedFourierMoments
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open MeasureTheory Filter Set
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Input1RegularityFourier

noncomputable def coord {m : ℕ} (j : Fin m) : E m→L[ℝ]ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) j
noncomputable def unit {m : ℕ} (i : Fin m) : E m := EuclideanSpace.single i (1:ℝ)
noncomputable def elementary {m : ℕ} (i j : Fin m) : E m→L[ℝ]E m := (coord j).smulRight (unit i)
noncomputable def entry {m : ℕ} (V : SpatialPoint→E m→L[ℝ]E m) (i j : Fin m) (z : SpatialPoint) :=
  coord i (V z (unit j))

theorem expand {m : ℕ} (x : E m) : ∑ i : Fin m, (coord i x) • unit i=x := by
  ext j
  change coord j (∑ i : Fin m, coord i x • unit i)=coord j x
  rw [map_sum]
  simp only [map_smul]
  change (∑ i : Fin m, x i*((EuclideanSpace.single i (1:ℝ)) j))=x j
  simp [EuclideanSpace.single_apply]

theorem matrix_apply {m : ℕ} (V : SpatialPoint→E m→L[ℝ]E m) (z : SpatialPoint) (x : E m) :
    V z x=∑ i : Fin m, ∑ j : Fin m, entry V i j z • elementary i j x := by
  calc
    _ = V z (∑ j : Fin m, coord j x • unit j) := congrArg (V z) (expand x).symm
    _ = ∑ j : Fin m, (coord j x) • V z (unit j) := by simp
    _ = ∑ j : Fin m, ∑ i : Fin m, entry V i j z • elementary i j x := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [←expand (V z (unit j)),Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (coord j x) • (coord i (V z (unit j)) • unit i) = coord i (V z (unit j)) • (coord j x • unit i)
      exact smul_comm .. 
    _ = _ := Finset.sum_comm

theorem entry_test {m : ℕ} {V : SpatialPoint→E m→L[ℝ]E m} (hV : ContDiffOn ℝ ∞ V spatialH)
    {χ : SpatialPoint→ℝ} (hc : Test χ) (i j : Fin m) : Test (fun z => χ z*entry V i j z) :=
  hc.mul_local ((coord i).contDiff.comp_contDiffOn (hV.clm_apply contDiffOn_const))

theorem potential_moment {m : ℕ} {V : SpatialPoint→E m→L[ℝ]E m} {f : SpatialPoint→E m}
    (hV : ContDiffOn ℝ ∞ V spatialH) (hf : Local f) {χ : SpatialPoint→ℝ} (hc : Test χ)
    (ξ : SpatialPoint) (θ : ℝ) : (∫ z, (χ z*wave ξ θ z) • V z (f z) ∂spatialMeasure) =
      ∑ i : Fin m, ∑ j : Fin m, elementary i j (moment f (fun z => χ z * entry V i j z) ξ θ) := by
  let g := fun (i j : Fin m) z => ((χ z*entry V i j z)*wave ξ θ z) • f z
  have hi (i j) : Integrable (g i j) spatialMeasure := moment_integrable hf (entry_test hV hc i j) ξ θ
  have eq (z : SpatialPoint) : (χ z*wave ξ θ z) • V z (f z) =
      ∑ i : Fin m, ∑ j : Fin m, elementary i j (g i j z) := by
    rw [matrix_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _;rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _;dsimp only [g];rw [smul_smul,map_smul];congr 1;ring
  simp only [eq,integral_finset_sum Finset.univ (fun i _ => integrable_finset_sum Finset.univ
    (fun j _ => (elementary i j).integrable_comp (hi i j)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum Finset.univ (fun j _ => (elementary i j).integrable_comp (hi i j))]
  exact Finset.sum_congr rfl (fun j _ => ((elementary i j).integral_comp_comm (hi i j)))

end Input1RegularityFourier
