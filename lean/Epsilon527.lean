import First527
set_option autoImplicit false
open Set KWGT231MinA
namespace KWGT231Min527

theorem closure_sq_bound {R : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ closure (HalfBall R)) :
    x 0^2 + x 1^2 + x 2^2 ≤ R^2 := by
  have hs : closure (HalfBall R) ⊆ {x : Fin 3 → ℝ | x 0^2 + x 1^2 + x 2^2 ≤ R^2} := by
    apply closure_minimal
    · intro y hy
      exact hy.1.le
    · exact isClosed_le (by fun_prop) continuous_const
  exact hs hx

theorem perturb_continuous {R e : ℝ} {v : (Fin 3 → ℝ) → ℝ}
    (hc : ContinuousOn v (closure (HalfBall R))) :
    ContinuousOn (perturb R e v) (closure (HalfBall R)) :=
  hc.add (quad_reg R e).continuous.continuousOn

theorem perturb_smooth {R e : ℝ} {v : (Fin 3 → ℝ) → ℝ}
    (hd : ContDiffOn ℝ 2 v (HalfBall R)) :
    ContDiffOn ℝ 2 (perturb R e v) (HalfBall R) :=
  hd.add (quad_reg R e).contDiffOn

theorem perturb_strict {R e : ℝ} {v : (Fin 3 → ℝ) → ℝ}
    (he : 0 < e) (hd : ContDiffOn ℝ 2 v (HalfBall R))
    (hl : ∀ x ∈ HalfBall R, claplace v x ≤ 0) :
    ∀ x ∈ HalfBall R, claplace (perturb R e v) x < 0 := by
  intro x hx
  rw [claplace_perturb e hx hd]
  linarith [hl x hx]

theorem perturb_boundary {R e : ℝ} {v : (Fin 3 → ℝ) → ℝ}
    (he : 0 < e) (hb : ∀ x ∈ frontier (HalfBall R), 0 ≤ v x) :
    ∀ x ∈ frontier (HalfBall R), 0 ≤ perturb R e v x := by
  intro x hx
  exact add_nonneg (hb x hx) (mul_nonneg he.le
    (sub_nonneg.mpr (closure_sq_bound (frontier_subset_closure hx))))

theorem epsilon_scalar {a c : ℝ} (h : ∀ e : ℝ, 0 < e → 0 ≤ a + e*c) : 0 ≤ a := by
  by_contra hn
  have ha : a < 0 := lt_of_not_ge hn
  by_cases hc : c ≤ 0
  · have ht := h 1 (by norm_num)
    nlinarith
  · have hcpos : 0 < c := lt_of_not_ge hc
    have he : 0 < -a/(2*c) := div_pos (neg_pos.mpr ha) (mul_pos (by norm_num) hcpos)
    have ht := h (-a/(2*c)) he
    have hm := div_mul_cancel₀ (-a) (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hcpos))
    nlinarith

theorem perturb_limit {R : ℝ} {v : (Fin 3 → ℝ) → ℝ}
    (h : ∀ e : ℝ, 0 < e → ∀ x ∈ HalfBall R, 0 ≤ perturb R e v x) :
    ∀ x ∈ HalfBall R, 0 ≤ v x := by
  intro x hx
  exact epsilon_scalar (fun e he => h e he x hx)

theorem epsilonPerturbationLimit : EpsilonPerturbationLimit := by
  intro R v hR hc hd hl hb
  exact ⟨(fun e he => ⟨perturb_continuous hc, perturb_smooth hd,
    perturb_strict he hd hl, perturb_boundary he hb⟩), perturb_limit⟩

theorem halfBallMinPrinciple : HalfBallMinPrinciple :=
  halfBallMinPrinciple_of_epsilon epsilonPerturbationLimit
end KWGT231Min527
