import Mathlib.Analysis.Calculus.Deriv.Pow
import CoordinateLaplacian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact

/-! A globally smooth quadratic perturbation on coordinate three-space.
Its negative constant Laplacian is proved using actual coordinate derivatives. -/
noncomputable section
namespace KWQuadraticPerturbation
open KWCoordinateLaplacian
open scoped Topology

def normSq (p : Point) : ℝ := p.1^2+p.2.1^2+p.2.2^2

def psi (C : ℝ) (p : Point) : ℝ := C-normSq p

theorem normSq_continuous : Continuous normSq := by
  exact ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2)).add
    ((continuous_snd.comp continuous_snd).pow 2)

theorem psi_continuous (C : ℝ) : Continuous (psi C) :=
  continuous_const.sub normSq_continuous

theorem scaled_continuous (C ε : ℝ) : Continuous (fun p => ε*psi C p) :=
  continuous_const.mul (psi_continuous C)

private theorem first_quad (C ε t : ℝ) :
    HasDerivAt (fun z : ℝ => ε*(C-z^2)) (-2*ε*t) t := by
  convert (((hasDerivAt_const t C).sub ((hasDerivAt_id t).pow 2)).const_mul ε) using 1
  simp only [id_eq]
  ring

private theorem second_quad (C ε t : ℝ) :
    HasDerivAt (deriv (fun z : ℝ => ε*(C-z^2))) (-2*ε) t := by
  have he : deriv (fun z : ℝ => ε*(C-z^2)) = (fun z => -2*ε*z) :=
    funext (fun z => (first_quad C ε z).deriv)
  rw [he]
  simpa using (hasDerivAt_id t).const_mul (-2*ε)

private theorem regular_quad (C ε t : ℝ) :
    SliceRegular1 (fun z : ℝ => ε*(C-z^2)) t :=
  ⟨Filter.Eventually.of_forall (fun z => (first_quad C ε z).differentiableAt),
    (second_quad C ε t).differentiableAt⟩

/-- The scaled perturbation has the required slice regularity and exact Laplacian. -/
theorem scaled_regular_laplacian (C ε : ℝ) (p : Point) :
    SliceRegular (fun q => ε*psi C q) p ∧ laplacian (fun q => ε*psi C q) p = -6*ε := by
  have hx : xSlice (fun q => ε*psi C q) p = (fun t => ε*((C-p.2.1^2-p.2.2^2)-t^2)) := by
    funext t
    unfold xSlice psi normSq
    ring
  have hw : wSlice (fun q => ε*psi C q) p = (fun t => ε*((C-p.1^2-p.2.2^2)-t^2)) := by
    funext t
    unfold wSlice psi normSq
    ring
  have hy : ySlice (fun q => ε*psi C q) p = (fun t => ε*((C-p.1^2-p.2.1^2)-t^2)) := by
    funext t
    unfold ySlice psi normSq
    ring
  constructor
  · unfold SliceRegular
    rw [hx,hw,hy]
    exact ⟨regular_quad _ _ _, regular_quad _ _ _, regular_quad _ _ _⟩
  · unfold laplacian
    rw [hx,hw,hy, (second_quad _ _ _).deriv, (second_quad _ _ _).deriv,
      (second_quad _ _ _).deriv]
    ring

theorem scaled_regular (C ε : ℝ) (p : Point) : SliceRegular (fun q => ε*psi C q) p :=
  (scaled_regular_laplacian C ε p).1

theorem scaled_laplacian (C ε : ℝ) (p : Point) : laplacian (fun q => ε*psi C q) p = -6*ε :=
  (scaled_regular_laplacian C ε p).2

theorem psi_regular (C : ℝ) (p : Point) : SliceRegular (psi C) p := by
  simpa only [one_mul] using scaled_regular C 1 p

theorem psi_laplacian (C : ℝ) (p : Point) : laplacian (psi C) p = -6 := by
  simpa only [one_mul, mul_one] using scaled_laplacian C 1 p

/-- A squared-coordinate bound makes the quadratic perturbation nonnegative. -/
theorem psi_nonnegative_on (K : Set Point) (C : ℝ)
    (hbound : ∀ p ∈ K, normSq p ≤ C) : ∀ p ∈ K, 0 ≤ psi C p := by
  intro p hp
  exact sub_nonneg.mpr (hbound p hp)

theorem scaled_nonnegative_on (K : Set Point) (C ε : ℝ) (hε : 0 ≤ ε)
    (hbound : ∀ p ∈ K, normSq p ≤ C) : ∀ p ∈ K, 0 ≤ ε*psi C p :=
  fun p hp => mul_nonneg hε (psi_nonnegative_on K C hbound p hp)

/-- Every compact domain has a finite squared-coordinate upper bound, including the empty domain. -/
theorem compact_normSq_bound (K : Set Point) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ p ∈ K, normSq p ≤ C := by
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp,hmax⟩ := hK.exists_isMaxOn hne normSq_continuous.continuousOn
    exact ⟨normSq p, hmax⟩
  · refine ⟨0, ?_⟩
    intro p hp
    exact False.elim (hne ⟨p,hp⟩)

#print axioms normSq_continuous
#print axioms psi_continuous
#print axioms scaled_continuous
#print axioms scaled_regular_laplacian
#print axioms scaled_regular
#print axioms scaled_laplacian
#print axioms psi_regular
#print axioms psi_laplacian
#print axioms psi_nonnegative_on
#print axioms scaled_nonnegative_on
#print axioms compact_normSq_bound
end KWQuadraticPerturbation
