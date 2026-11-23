import BoundedCompositionL2

noncomputable section
namespace KWBoundedComposition
open KWTargetPerturbation KWA3EuclideanCoordinates MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
variable {F : Type*} [NormedAddCommGroup F]

theorem StrongL2.congr {μ : Measure Point} {u u' : ℕ → Point → F} {v v' : Point → F}
    (h : StrongL2 μ u v) (hu : ∀ n, u n =ᵐ[μ] u' n) (hv : v =ᵐ[μ] v') :
    StrongL2 μ u' v' := by
  refine ⟨fun n => (memLp_congr_ae (hu n)).mp (h.sequence_memLp n),
    (memLp_congr_ae hv).mp h.limit_memLp, ?_⟩
  have he n : eLpNorm (fun p => u n p - v p) 2 μ =
      eLpNorm (fun p => u' n p - v' p) 2 μ :=
    eLpNorm_congr_ae ((hu n).sub hv)
  simpa only [he] using h.error_tendsto

theorem StrongL2.zero (μ : Measure Point) :
    StrongL2 μ (fun _ _ => (0 : F)) (fun _ => 0) := by
  refine ⟨fun _ => MemLp.zero', MemLp.zero', ?_⟩
  simp

theorem StrongL2.add {μ : Measure Point} {u w : ℕ → Point → F} {v z : Point → F}
    (hu : StrongL2 μ u v) (hw : StrongL2 μ w z) :
    StrongL2 μ (fun n p => u n p + w n p) (fun p => v p + z p) := by
  refine ⟨fun n => (hu.sequence_memLp n).add (hw.sequence_memLp n),
    hu.limit_memLp.add hw.limit_memLp, ?_⟩
  have ht := hu.error_tendsto.add hw.error_tendsto
  simp only [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le _)
  intro n
  dsimp only
  have he : (fun p => u n p + w n p - (v p + z p)) =
      (fun p => u n p - v p) + (fun p => w n p - z p) := by
    ext p; simp only [Pi.add_apply]; abel
  rw [he]
  exact eLpNorm_add_le ((hu.sequence_memLp n).sub hu.limit_memLp).1
    ((hw.sequence_memLp n).sub hw.limit_memLp).1 (by norm_num)

theorem StrongL2.sum {ι : Type*} (s : Finset ι) {μ : Measure Point}
    {u : ι → ℕ → Point → F} {v : ι → Point → F}
    (h : ∀ i ∈ s, StrongL2 μ (u i) (v i)) :
    StrongL2 μ (fun n p => ∑ i ∈ s, u i n p) (fun p => ∑ i ∈ s, v i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (StrongL2.zero (F := F) μ)
  | @insert a s ha ih =>
    have hh := (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simpa only [Finset.sum_insert ha] using hh

def basisMap (a : FieldIndex) : ℝ →L[ℝ] EuclideanState :=
  (LinearMap.toSpanSingleton ℝ EuclideanState (EuclideanSpace.single a 1)).toContinuousLinearMap

theorem basisMap_sum (v : EuclideanState) :
    (∑ a : FieldIndex, basisMap a (v a)) = v := by
  classical
  ext b
  change (PiLp.projₗ (𝕜 := ℝ) (p := 2) (β := fun _ : FieldIndex => ℝ) b)
    (∑ a : FieldIndex, basisMap a (v a)) = v b
  rw [map_sum]
  simp [basisMap, PiLp.projₗ, EuclideanSpace.single_apply, PiLp.smul_apply]

/-- Finite coordinate assembly keeps the Euclidean 24-slot norm. -/
theorem StrongL2.of_euclidean_components {μ : Measure Point}
    {u : ℕ → Point → EuclideanState} {v : Point → EuclideanState}
    (h : ∀ a, StrongL2 μ (fun n p => u n p a) (fun p => v p a)) :
    StrongL2 μ u v := by
  have hs := StrongL2.sum Finset.univ (fun a _ =>
    (h a).lipschitz_comp (basisMap a).lipschitz (map_zero _))
  simpa only [basisMap_sum] using hs

end KWBoundedComposition
