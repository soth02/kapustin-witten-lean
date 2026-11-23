import WeakScalarComparison
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
set_option autoImplicit false
noncomputable section
namespace KWComparison651
open Set KWCoordinateLaplacian KWQuadraticPerturbation

/-- Bounded comparison with the differential inequality only on the positivity set.
This is the compact step used in 648 Step 5; it is not an unbounded-domain theorem. -/
theorem compact_positive_comparison (K : Set Point) (hK : IsCompact K)
    (u v : Point → ℝ) (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    (hreg : ∀ p ∈ interior K, v p < u p → SliceRegular u p ∧ SliceRegular v p)
    (hboundary : ∀ p ∈ K \ interior K, u p ≤ v p)
    (hlap : ∀ p ∈ interior K, v p < u p → laplacian v p ≤ laplacian u p) :
    ∀ p ∈ K, u p ≤ v p := by
  obtain ⟨C, hC⟩ := compact_normSq_bound K hK
  have hpsi := psi_nonnegative_on K C hC
  have hpert : ∀ ε : ℝ, 0 < ε → ∀ p ∈ K, u p ≤ v p + ε * psi C p := by
    intro ε hε p hp
    by_contra hn
    have hpos : 0 < u p - (v p + ε * psi C p) := sub_pos.mpr (lt_of_not_ge hn)
    obtain ⟨a, hai, ha, hm⟩ := KWCompactScalarComparison.positive_interior_max K hK
      (fun q => u q - (v q + ε * psi C q))
      (hu.sub (hv.add (scaled_continuous C ε).continuousOn))
      (fun q hq => by
        change u q - (v q + ε * psi C q) ≤ 0
        exact sub_nonpos.mpr (le_trans (hboundary q hq)
          (le_add_of_nonneg_right (mul_nonneg hε.le (hpsi q hq.1))))) p hp hpos
    change 0 < u a - (v a + ε * psi C a) at ha
    have hva : v a < u a := by
      have := mul_nonneg hε.le (hpsi a (interior_subset hai))
      linarith
    obtain ⟨hru, hrv⟩ := hreg a hai hva
    have hrvp := sliceRegular_add hrv (scaled_regular C ε a)
    have hh := laplacian_nonpos _ a hm (sliceRegular_sub hru hrvp)
    rw [laplacian_sub hru hrvp, laplacian_add hrv (scaled_regular C ε a),
      scaled_laplacian] at hh
    have := hlap a hai hva
    linarith
  intro p hp
  by_contra hn
  have hd : 0 < u p - v p := sub_pos.mpr (lt_of_not_ge hn)
  have hden : 0 < 2 * (psi C p + 1) := by linarith [hpsi p hp]
  let ε := (u p - v p) / (2 * (psi C p + 1))
  have he : 0 < ε := div_pos hd hden
  have heq : ε * (2 * (psi C p + 1)) = u p - v p := div_mul_cancel₀ _ hden.ne'
  have := hpert ε he p hp
  nlinarith [mul_nonneg he.le (hpsi p hp)]

/-- The exact polynomial from 648 Step 5, in tuple spatial coordinates. -/
noncomputable def harmonicBarrier (p : Point) : ℝ :=
  29/30 + p.2.2 + (p.1^2 + p.2.1^2 - 2*p.2.2^2)/84 +
    (3*(p.1^2+p.2.1^2)^2 - 24*p.2.2^2*(p.1^2+p.2.1^2) + 8*p.2.2^4)/140

noncomputable def quartic (c0 c1 c2 c4 s : ℝ) : ℝ := c0 + c1*s + c2*s^2 + c4*s^4

theorem quartic_first (c0 c1 c2 c4 s : ℝ) :
    HasDerivAt (quartic c0 c1 c2 c4) (c1 + 2*c2*s + 4*c4*s^3) s := by
  convert (((hasDerivAt_const s c0).add ((hasDerivAt_id s).const_mul c1)).add
    (((hasDerivAt_id s).pow 2).const_mul c2)).add
      (((hasDerivAt_id s).pow 4).const_mul c4) using 1 <;> simp only [quartic, id_eq] <;> ring

theorem quartic_second (c0 c1 c2 c4 s : ℝ) :
    HasDerivAt (deriv (quartic c0 c1 c2 c4)) (2*c2 + 12*c4*s^2) s := by
  have he : deriv (quartic c0 c1 c2 c4) = fun t => c1 + 2*c2*t + 4*c4*t^3 :=
    funext fun t => (quartic_first c0 c1 c2 c4 t).deriv
  rw [he]
  convert ((hasDerivAt_const s c1).add ((hasDerivAt_id s).const_mul (2*c2))).add
    (((hasDerivAt_id s).pow 3).const_mul (4*c4)) using 1 <;> simp only [id_eq] <;> ring

theorem quartic_regular (c0 c1 c2 c4 s : ℝ) : SliceRegular1 (quartic c0 c1 c2 c4) s :=
  ⟨Filter.Eventually.of_forall (fun t => (quartic_first c0 c1 c2 c4 t).differentiableAt),
    (quartic_second c0 c1 c2 c4 s).differentiableAt⟩

theorem harmonicBarrier_jets (p : Point) :
    SliceRegular harmonicBarrier p ∧ laplacian harmonicBarrier p = 0 := by
  have hx : xSlice harmonicBarrier p =
      quartic (29/30+p.2.2+(p.2.1^2-2*p.2.2^2)/84+
        (3*p.2.1^4-24*p.2.2^2*p.2.1^2+8*p.2.2^4)/140)
        0 (1/84+(6*p.2.1^2-24*p.2.2^2)/140) (3/140) := by
    funext t; unfold xSlice harmonicBarrier quartic; ring
  have hw : wSlice harmonicBarrier p =
      quartic (29/30+p.2.2+(p.1^2-2*p.2.2^2)/84+
        (3*p.1^4-24*p.2.2^2*p.1^2+8*p.2.2^4)/140)
        0 (1/84+(6*p.1^2-24*p.2.2^2)/140) (3/140) := by
    funext t; unfold wSlice harmonicBarrier quartic; ring
  have hy : ySlice harmonicBarrier p =
      quartic (29/30+(p.1^2+p.2.1^2)/84+3*(p.1^2+p.2.1^2)^2/140)
        1 (-2/84-24*(p.1^2+p.2.1^2)/140) (8/140) := by
    funext t; unfold ySlice harmonicBarrier quartic; ring
  constructor
  · unfold SliceRegular
    rw [hx, hw, hy]
    exact ⟨quartic_regular _ _ _ _ _, quartic_regular _ _ _ _ _, quartic_regular _ _ _ _ _⟩
  · unfold laplacian
    rw [hx, hw, hy, (quartic_second _ _ _ _ _).deriv,
      (quartic_second _ _ _ _ _).deriv, (quartic_second _ _ _ _ _).deriv]
    ring

theorem barrier_center : harmonicBarrier (0,0,0) = 29/30 := by norm_num [harmonicBarrier]

theorem barrier_sphere (p : Point) (hp : p.1^2+p.2.1^2+p.2.2^2 = 1) :
    harmonicBarrier p = 1+p.2.2-p.2.2^2/4+p.2.2^4/4 := by
  unfold harmonicBarrier
  have he : p.1^2+p.2.1^2 = 1-p.2.2^2 := by linarith
  rw [he]
  ring
end KWComparison651
