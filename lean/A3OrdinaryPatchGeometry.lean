import A3ActualBackgroundHolderGeometry
import A3OrdinaryStep
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace KWA3OrdinaryPatchGeometry
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace
open KWA3ActualBackgroundHolderGeometry Set Metric
open scoped ContDiff

def patch (K : Set BoundaryPoint) (h : ℝ) : Set Point :=
  {p | boundaryPoint p ∈ K ∧ 0 < p 3 ∧ p 3 ≤ h}

def radius (r : ℝ) (n : ℕ) : ℝ := r / (n+2)

theorem radius_pos (r : ℝ) (hr : 0 < r) (n : ℕ) : 0 < radius r n := by
  unfold radius
  positivity

theorem radius_lt (r : ℝ) (hr : 0 < r) (n : ℕ) : radius r (n+1) < radius r n := by
  unfold radius
  apply div_lt_div_of_pos_left hr (by positivity)
  push_cast
  linarith

theorem radius_le (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : radius r n ≤ r := by
  unfold radius
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n+2)).mpr
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem patch_height (K : Set BoundaryPoint) (h : ℝ) (hh : h ≤ 1) :
    HeightPatch (patch K h) := fun _ hp => ⟨hp.2.1,hp.2.2.trans hh⟩

theorem patch_mono {K J : Set BoundaryPoint} {h t : ℝ} (hK : K ⊆ J) (ht : h ≤ t) :
    patch K h ⊆ patch J t := fun _ hp => ⟨hK hp.1,hp.2.1,hp.2.2.trans ht⟩

theorem patch_complement_open (K : Set BoundaryPoint) (h : ℝ) (hK : IsClosed K) :
    IsOpen (halfSpace \ patch K h) := by
  have hbp : Continuous boundaryPoint := by
    apply continuous_pi
    intro i
    fin_cases i <;> exact continuous_apply _
  have he : halfSpace \ patch K h =
      halfSpace ∩ ({p : Point | boundaryPoint p ∈ K} ∩ {p | p 3 ≤ h})ᶜ := by
    ext p
    simp only [mem_diff,mem_inter_iff,mem_compl_iff,mem_setOf_eq,patch]
    change (0<p 3 ∧ ¬(boundaryPoint p∈K ∧ 0<p 3 ∧ p 3≤h)) ↔ _
    tauto
  rw [he]
  exact (isOpen_lt continuous_const (continuous_apply 3)).inter
    ((hK.preimage hbp).inter (isClosed_le (continuous_apply 3) continuous_const)).isOpen_compl

theorem compact_buffer (K O : Set BoundaryPoint) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ r : ℝ, 0<r ∧ IsCompact (cthickening r K) ∧ cthickening r K ⊆ O := by
  obtain ⟨r,hr,hro⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨t,ht,htc⟩ := hK.exists_isCompact_cthickening
  refine ⟨min r t,lt_min hr ht,?_,?_⟩
  · exact htc.of_isClosed_subset isClosed_cthickening
      (cthickening_mono (min_le_right r t) K)
  · exact (cthickening_mono (min_le_left r t) K).trans hro

/-- One explicit infinite nested family supplies every finite requested depth.
Closed thickening buffers retain holes in the ordinary set. -/
theorem buffered_family (K O : Set BoundaryPoint) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (cap : ℝ) (hcap : 0<cap) :
    ∃ r t : ℝ, 0<r ∧ 0<t ∧ t≤1 ∧ t≤cap ∧
      (∀ n : ℕ, IsCompact (cthickening (radius r n) K) ∧
        cthickening (radius r n) K ⊆ O ∧
        HeightPatch (patch (cthickening (radius r n) K) (radius t n)) ∧
        IsOpen (halfSpace \ patch (cthickening (radius r n) K) (radius t n))) ∧
      (∀ n : ℕ, patch (cthickening (radius r (n+1)) K) (radius t (n+1)) ⊆
        patch (cthickening (radius r n) K) (radius t n)) ∧
      (∀ n : ℕ, patch K (radius t n) ⊆
        patch (cthickening (radius r n) K) (radius t n)) := by
  obtain ⟨r,hr,hrc,hro⟩ := compact_buffer K O hK hO hKO
  let t := min cap 1
  have ht : 0<t := lt_min hcap zero_lt_one
  refine ⟨r,t,hr,ht,min_le_right _ _,min_le_left _ _,?_,?_,?_⟩
  · intro n
    have hs := cthickening_mono (radius_le r hr.le n) K
    exact ⟨hrc.of_isClosed_subset isClosed_cthickening hs,hs.trans hro,
      patch_height _ _ ((radius_le t ht.le n).trans (min_le_right _ _)),
      patch_complement_open _ _ isClosed_cthickening⟩
  · intro n
    exact patch_mono (cthickening_mono (radius_lt r hr n).le K) (radius_lt t ht n).le
  · intro n
    exact patch_mono (self_subset_cthickening K) le_rfl

end KWA3OrdinaryPatchGeometry
