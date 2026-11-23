import BoundedCompositionL2
import WeakEntryComponents

noncomputable section
set_option autoImplicit false
namespace KWBoundedComposition
open KWTargetPerturbation KWTargetEnergy MeasureTheory Filter Set
open scoped ENNReal Topology
variable {F : Type*} [NormedAddCommGroup F]

theorem memLp_global_of_support (mu : Measure Point) (K : Set Point)
    (hK : MeasurableSet K) (f : Point→F) (hs : Function.support f⊆K)
    (hf : MemLp f 2 (mu.restrict K)) : MemLp f 2 mu := by
  have h := (memLp_indicator_iff_restrict hK).mpr hf
  rwa [Set.indicator_eq_self.2 hs] at h

theorem StrongL2.global_of_support {mu : Measure Point} {K : Set Point}
    (hK : MeasurableSet K) {u : ℕ→Point→F} {v : Point→F}
    (h : StrongL2 (mu.restrict K) u v)
    (hu : ∀n,Function.support (u n)⊆K) (hv : Function.support v⊆K) :
    StrongL2 mu u v := by
  refine ⟨fun n=>memLp_global_of_support mu K hK (u n) (hu n) (h.sequence_memLp n),
    memLp_global_of_support mu K hK v hv h.limit_memLp,?_⟩
  have he (n : ℕ) : Function.support (fun p=>u n p-v p)⊆K :=
    (Function.support_sub _ _).trans (union_subset (hu n) hv)
  simpa only [eLpNorm_restrict_eq_of_support_subset (he _)] using h.error_tendsto

/-- A compact cutoff supported in the open half-space has exactly the same
strong L2 limit when regarded on all of Euclidean four-space. -/
theorem StrongL2.global_from_halfSpace {K : Set Point} (hK : MeasurableSet K)
    (hKH : K⊆halfSpace) {u : ℕ→Point→F} {v : Point→F}
    (h : StrongL2 (halfSpaceMeasure.restrict K) u v)
    (hu : ∀n,Function.support (u n)⊆K) (hv : Function.support v⊆K) :
    StrongL2 volume u v := by
  have hm : halfSpaceMeasure.restrict K=volume.restrict K :=
    Measure.restrict_restrict_of_subset hKH
  rw [hm] at h
  exact h.global_of_support hK hu hv

theorem ae_limit_global_of_support {mu : Measure Point} {K : Set Point}
    (hK : MeasurableSet K) {u : ℕ→Point→F} {v : Point→F}
    (h : ∀ᵐp ∂mu.restrict K,Tendsto (fun n=>u n p) atTop (𝓝 (v p)))
    (hu : ∀n,Function.support (u n)⊆K) (hv : Function.support v⊆K) :
    ∀ᵐp ∂mu,Tendsto (fun n=>u n p) atTop (𝓝 (v p)) := by
  have hi := (ae_restrict_iff' hK).mp h
  filter_upwards [hi] with p hp
  by_cases hpk : p∈K
  · exact hp hpk
  · have hn (n : ℕ) : u n p=0 := by
      by_contra hh
      exact hpk (hu n hh)
    have hvp : v p=0 := by
      by_contra hh
      exact hpk (hv hh)
    simp only [hn,hvp]
    exact tendsto_const_nhds

end KWBoundedComposition
