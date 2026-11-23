import Definitions608R277
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
set_option autoImplicit false
open Filter Set Metric
open scoped Topology ContDiff

namespace Input2InteriorCompactCutoff059

theorem one_bump_neighborhood (c : KWSeamm280.X3) (b : ContDiffBump c)
    (x : KWSeamm280.X3) (hx : x ∈ ball c b.rIn) :
    (b : KWSeamm280.X3 → ℝ) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
  b.eventuallyEq_one_of_mem_ball hx

-- All four conclusions below concern this same finite product.
noncomputable def finiteCutoff {ι : Type*} (s : Finset ι)
    (c : ι → KWSeamm280.X3) (b : ∀ i, ContDiffBump (c i)) : KWSeamm280.X3 → ℝ :=
  fun x => 1 - ∏ i ∈ s, (1 - b i x)

theorem finiteCutoff_smooth {ι : Type*} (s : Finset ι)
    (c : ι → KWSeamm280.X3) (b : ∀ i, ContDiffBump (c i)) :
    ContDiff ℝ ∞ (finiteCutoff s c b) :=
  contDiff_const.sub (contDiff_prod fun i _ => contDiff_const.sub (b i).contDiff)

theorem finiteCutoff_tsupport {ι : Type*} (s : Finset ι)
    (c : ι → KWSeamm280.X3) (b : ∀ i, ContDiffBump (c i)) :
    tsupport (finiteCutoff s c b) ⊆ ⋃ i ∈ s, closedBall (c i) (b i).rOut := by
  classical
  apply closure_minimal _ (isClosed_biUnion_finset fun i _ => isClosed_closedBall)
  intro x hx
  by_contra hn
  have hz : ∀ i ∈ s, b i x = 0 := by
    intro i hi
    apply (b i).zero_of_le_dist
    have hnot : x ∉ closedBall (c i) (b i).rOut := by
      intro h
      exact hn (mem_iUnion₂.mpr ⟨i, hi, h⟩)
    exact (not_le.mp hnot).le
  have hzero : finiteCutoff s c b x = 0 := by
    unfold finiteCutoff
    have hp : (∏ i ∈ s, (1 - b i x)) = 1 :=
      Finset.prod_eq_one fun i hi => by rw [hz i hi]; exact sub_zero 1
    rw [hp, sub_self]
  exact hx hzero

theorem finiteCutoff_compact {ι : Type*} (s : Finset ι)
    (c : ι → KWSeamm280.X3) (b : ∀ i, ContDiffBump (c i)) :
    HasCompactSupport (finiteCutoff s c b) := by
  exact (s.finite_toSet.isCompact_biUnion fun i _ => isCompact_closedBall (c i) (b i).rOut).of_isClosed_subset
    isClosed_closure (finiteCutoff_tsupport s c b)

theorem finiteCutoff_one {ι : Type*} (s : Finset ι)
    (c : ι → KWSeamm280.X3) (b : ∀ i, ContDiffBump (c i))
    (x : KWSeamm280.X3) (i : ι) (hi : i ∈ s) (hx : x ∈ ball (c i) (b i).rIn) :
    finiteCutoff s c b =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
  classical
  filter_upwards [(b i).eventuallyEq_one_of_mem_ball hx] with y hy
  have hp : (∏ j ∈ s, (1 - b j y)) = 0 :=
    Finset.prod_eq_zero hi (by simpa using congrArg (fun z : ℝ => 1 - z) hy)
  simp only [finiteCutoff, hp, sub_zero]

theorem compact_interior_cutoff (K : Set KWSeamm280.X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : KWSeamm280.X3 | 0 < x 2}) :
    ∃ eta : KWSeamm280.X3 → ℝ,
      ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ {x : KWSeamm280.X3 | 0 < x 2} ∧
      ∀ x ∈ K, eta =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
  classical
  by_cases he : K = ∅
  · subst K
    refine ⟨(fun _ => 0), contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · simp [tsupport, Function.support]
    · intro x hx
      exact False.elim hx
  have hopen : IsOpen {x : KWSeamm280.X3 | 0 < x 2} :=
    isOpen_lt continuous_const (continuous_apply 2)
  have hr : ∀ x : K, ∃ r : ℝ, 0 < r ∧ closedBall x.val r ⊆ {y : KWSeamm280.X3 | 0 < y 2} := by
    intro x
    exact nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds (hKpos x.property))
  choose r hrpos hrsub using hr
  let b : ∀ x : K, ContDiffBump x.val := fun x =>
    ⟨r x / 2, r x, half_pos (hrpos x), half_lt_self (hrpos x)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => ball x.val (b x).rIn)
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (b ⟨x, hx⟩).rIn_pos⟩)
  refine ⟨finiteCutoff s Subtype.val b, finiteCutoff_smooth s Subtype.val b,
    finiteCutoff_compact s Subtype.val b, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (finiteCutoff_tsupport s Subtype.val b hx)
    exact hrsub i hxi
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact finiteCutoff_one s Subtype.val b x i hi hxi

end Input2InteriorCompactCutoff059
