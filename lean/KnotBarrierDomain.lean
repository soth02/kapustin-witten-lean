import KnotValueDefinitions
import FinitePunctureComparison

/-! The bounded punctured-domain comparison uses the entire positive
half-ball. Its flat boundary and its missing central point are explicit. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotBarrierDomain
open KWCoordinateLaplacian Set Filter
open scoped Topology

def origin (x : ℝ) : Point := (x,0,0)
def square (x : ℝ) (p : Point) : ℝ := (p.1-x)^2+p.2.1^2+p.2.2^2
def radius (x : ℝ) (p : Point) : ℝ := Real.sqrt (square x p)
def halfBall (x r : ℝ) : Set Point := {p | 0 < p.2.2 ∧ square x p < r^2}

theorem square_nonnegative (x : ℝ) (p : Point) : 0 ≤ square x p := by
  dsimp [square]
  positivity

theorem square_continuous (x : ℝ) : Continuous (square x) := by
  unfold square
  fun_prop

theorem radius_continuous (x : ℝ) : Continuous (radius x) :=
  Real.continuous_sqrt.comp (square_continuous x)

theorem radius_square (x : ℝ) (p : Point) : (radius x p)^2 = square x p :=
  Real.sq_sqrt (square_nonnegative x p)

theorem halfBall_open (x r : ℝ) : IsOpen (halfBall x r) :=
  (isOpen_lt continuous_const continuous_snd.snd).inter
    (isOpen_lt (square_continuous x) continuous_const)

theorem radius_mem_iff (x r : ℝ) (p : Point) (hr : 0 < r) :
    p ∈ halfBall x r ↔ 0 < p.2.2 ∧ radius x p < r := by
  have hsq := radius_square x p
  have hn : 0 ≤ radius x p := Real.sqrt_nonneg _
  constructor
  · intro hp
    exact ⟨hp.1,by nlinarith [hp.2]⟩
  · intro hp
    exact ⟨hp.1,by nlinarith [hp.2]⟩

theorem halfBall_bounded (x r : ℝ) (hr : 0 < r) : Bornology.IsBounded (halfBall x r) := by
  apply (Metric.isBounded_ball (x := origin x) (r := r)).subset
  intro p hp
  have hs : (p.1-x)^2+p.2.1^2+p.2.2^2 < r^2 := hp.2
  have hx : |p.1-x| < r := abs_lt.mpr ⟨by nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2],
    by nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2]⟩
  have hw : |p.2.1| < r := abs_lt.mpr ⟨by nlinarith [sq_nonneg (p.1-x),sq_nonneg p.2.2],
    by nlinarith [sq_nonneg (p.1-x),sq_nonneg p.2.2]⟩
  have hy : |p.2.2| < r := abs_lt.mpr ⟨by nlinarith [sq_nonneg (p.1-x),sq_nonneg p.2.1],
    by nlinarith [sq_nonneg (p.1-x),sq_nonneg p.2.1]⟩
  change max |p.1-x| (max |p.2.1-0| |p.2.2-0|) < r
  simpa only [sub_zero] using max_lt hx (max_lt hw hy)

theorem frontier_facts (x r : ℝ) (p : Point) (hp : p ∈ frontier (halfBall x r)) :
    0 ≤ p.2.2 ∧ square x p ≤ r^2 ∧ (p.2.2 = 0 ∨ square x p = r^2) := by
  have hclosed : IsClosed {p : Point | 0 ≤ p.2.2 ∧ square x p ≤ r^2} :=
    (isClosed_le continuous_const continuous_snd.snd).inter
      (isClosed_le (square_continuous x) continuous_const)
  have hsub : closure (halfBall x r) ⊆ {p : Point | 0 ≤ p.2.2 ∧ square x p ≤ r^2} :=
    closure_minimal (fun p hp => ⟨hp.1.le,hp.2.le⟩) hclosed
  obtain ⟨hy,hs⟩ := hsub hp.1
  refine ⟨hy,hs,?_⟩
  by_cases hy0 : p.2.2 = 0
  · exact Or.inl hy0
  · right
    by_contra hn
    have hi : p ∈ halfBall x r := ⟨lt_of_le_of_ne hy (Ne.symm hy0),lt_of_le_of_ne hs hn⟩
    exact hp.2 (by rwa [(halfBall_open x r).interior_eq])

theorem origin_frontier (x r : ℝ) (hr : 0 < r) : origin x ∈ frontier (halfBall x r) := by
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro delta hdelta
    let h : ℝ := min r delta/2
    have hh : 0 < h := by dsimp [h]; positivity
    have hhr : h < r := by have := min_le_left r delta; dsimp [h]; linarith
    have hhd : h < delta := by have := min_le_right r delta; dsimp [h]; linarith
    refine ⟨(x,0,h),⟨hh,?_⟩,?_⟩
    · change (x-x)^2+0^2+h^2 < r^2
      nlinarith
    · simpa [Prod.dist_eq,Real.dist_eq,origin,abs_of_pos hh,abs_of_neg (neg_neg_of_pos hh)] using
        (show 0 < delta ∧ h < delta from ⟨hdelta,hhd⟩)
  · rw [(halfBall_open x r).interior_eq]
    intro hp
    exact (lt_irrefl (0:ℝ)) hp.1

end KWKnotBarrierDomain
