import Barrier651
set_option autoImplicit false
noncomputable section
namespace KWComparison651
open KWCoordinateLaplacian KWQuadraticPerturbation

noncomputable def barrierFamily (k a b c : ℝ) (p : Point) : ℝ :=
  k+a*p.2.2+b*(p.1^2+p.2.1^2-2*p.2.2^2)+
    c*(3*(p.1^2+p.2.1^2)^2-24*p.2.2^2*(p.1^2+p.2.1^2)+8*p.2.2^4)

theorem barrierFamily_jets (k a b c : ℝ) (p : Point) :
    SliceRegular (barrierFamily k a b c) p ∧ laplacian (barrierFamily k a b c) p = 0 := by
  have hx : xSlice (barrierFamily k a b c) p =
      quartic (k+a*p.2.2+b*(p.2.1^2-2*p.2.2^2)+
        c*(3*p.2.1^4-24*p.2.2^2*p.2.1^2+8*p.2.2^4))
        0 (b+c*(6*p.2.1^2-24*p.2.2^2)) (3*c) := by
    funext t; unfold xSlice barrierFamily quartic; ring
  have hw : wSlice (barrierFamily k a b c) p =
      quartic (k+a*p.2.2+b*(p.1^2-2*p.2.2^2)+
        c*(3*p.1^4-24*p.2.2^2*p.1^2+8*p.2.2^4))
        0 (b+c*(6*p.1^2-24*p.2.2^2)) (3*c) := by
    funext t; unfold wSlice barrierFamily quartic; ring
  have hy : ySlice (barrierFamily k a b c) p =
      quartic (k+b*(p.1^2+p.2.1^2)+3*c*(p.1^2+p.2.1^2)^2)
        a (-2*b-24*c*(p.1^2+p.2.1^2)) (8*c) := by
    funext t; unfold ySlice barrierFamily quartic; ring
  constructor
  · unfold SliceRegular
    rw [hx, hw, hy]
    exact ⟨quartic_regular _ _ _ _ _, quartic_regular _ _ _ _ _, quartic_regular _ _ _ _ _⟩
  · unfold laplacian
    rw [hx, hw, hy, (quartic_second _ _ _ _ _).deriv,
      (quartic_second _ _ _ _ _).deriv, (quartic_second _ _ _ _ _).deriv]
    ring

noncomputable def scaledBarrier (L t : ℝ) : Point → ℝ :=
  barrierFamily (L*29/30) (L*t) (L*t^2/84) (L*t^4/140)

theorem scaledBarrier_eq (L t : ℝ) (p : Point) :
    scaledBarrier L t p = L * harmonicBarrier (t*p.1,t*p.2.1,t*p.2.2) := by
  unfold scaledBarrier barrierFamily harmonicBarrier
  ring

theorem scaledBarrier_jets (L t : ℝ) (p : Point) :
    SliceRegular (scaledBarrier L t) p ∧ laplacian (scaledBarrier L t) p = 0 :=
  barrierFamily_jets _ _ _ _ p

theorem scaledBarrier_continuous (L t : ℝ) : Continuous (scaledBarrier L t) := by
  unfold scaledBarrier barrierFamily
  fun_prop

theorem scaledBarrier_parameter_continuous (L : ℝ) (p : Point) :
    Continuous (fun t => scaledBarrier L t p) := by
  unfold scaledBarrier barrierFamily
  fun_prop

theorem scaledBarrier_at_zero (L : ℝ) (p : Point) : scaledBarrier L 0 p = L*29/30 := by
  simp [scaledBarrier, barrierFamily]

theorem scaledBarrier_nonnegative (L t : ℝ) (hL : 0 ≤ L) (p : Point)
    (hp : t^2 * normSq p ≤ 1) : 0 ≤ scaledBarrier L t p := by
  rw [scaledBarrier_eq]
  apply mul_nonneg hL (harmonicBarrier_nonnegative _ ?_)
  convert hp using 1 <;> unfold normSq <;> ring

theorem scaledBarrier_cap (L t : ℝ) (hL : 0 ≤ L) (ht : 0 ≤ t) (p : Point)
    (hy : 0 ≤ p.2.2) (hp : t^2 * normSq p = 1) : L ≤ scaledBarrier L t p := by
  have hsq : (t*p.1)^2+(t*p.2.1)^2+(t*p.2.2)^2 = 1 := by
    convert hp using 1 <;> unfold normSq <;> ring
  rw [scaledBarrier_eq, barrier_sphere _ hsq]
  have hh := barrier_q_upper_cap (t*p.2.2) (mul_nonneg ht hy)
    (by nlinarith [sq_nonneg (t*p.1), sq_nonneg (t*p.2.1)])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hL
end KWComparison651
