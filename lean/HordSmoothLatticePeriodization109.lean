import HordCompactLatticeSupport109
import Mathlib.Algebra.BigOperators.Finprod

/-! Smooth lattice periodization (planner unit gm/109/U109P, Written 1095 PROOF section 4).

For a globally smooth compactly supported scalar `psi` with `tsupport psi ⊆ Slab`, the literal
periodization `q ↦ ∑ᶠ m, psi (q + tau k m)` is globally `ContDiff ℝ ∞`, `tau`-periodic, has the
four coordinate derivatives `∑ᶠ m, fderiv ℝ psi (q + tau k m) (Pi.single i 1)`, and vanishes on
both closed height margins.  The finite-support input is the accepted
`HordCompactLatticeSupport109.finite_translates_on_tangential_box`, applied on the closed
horizontal box of radius `‖p‖ + 1`, which contains the open ball `ball p 1`; on that ball the
`finsum` equals ONE finite sum over `indexBox M`, and every derivative statement is read off that
finite sum.  No infinite derivative series is interchanged. -/

open HordCompactLocalIntegrability843
open scoped ContDiff BigOperators
set_option autoImplicit false
namespace HordSmoothLatticePeriodization109

/-- `tau k` is additive in the lattice index. -/
theorem tau_add (k : ℕ) (m n : Fin 3 → ℤ) : tau k (m + n) = tau k m + tau k n := by
  funext i
  by_cases h : (i : ℕ) < 3
  · simp only [tau, Pi.add_apply, dif_pos h, Int.cast_add]
    ring
  · simp only [tau, Pi.add_apply, dif_neg h, add_zero]

/-- Points of the open unit ball about `p` lie in the closed horizontal box of radius `‖p‖ + 1`. -/
theorem coord_le_of_mem_ball {p q : KWTargetPerturbation.Point} (hq : q ∈ Metric.ball p 1)
    (j : Fin 3) : |q (Fin.castSucc j)| ≤ ‖p‖ + 1 := by
  have h1 : ‖q - p‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hq
  have h2 : ‖q‖ ≤ ‖p‖ + 1 := by
    calc ‖q‖ = ‖(q - p) + p‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - p‖ + ‖p‖ := norm_add_le _ _
      _ ≤ ‖p‖ + 1 := by linarith
  calc |q (Fin.castSucc j)| = ‖q (Fin.castSucc j)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖q‖ := norm_le_pi_norm q _
    _ ≤ ‖p‖ + 1 := h2

/-- First test: accepted F on the larger closed box gives ONE `M`, chosen before `q` and `m`,
that kills every translate outside `indexBox M` on the whole open ball `ball p 1`. -/
theorem local_finite_support (k : ℕ) (psi : KWTargetPerturbation.Point → ℝ)
    (hcs : HasCompactSupport psi) (p : KWTargetPerturbation.Point) :
    ∃ M : ℕ, ∀ q ∈ Metric.ball p 1, ∀ m : Fin 3 → ℤ, m ∉ indexBox M →
      psi (q + tau k m) = 0 := by
  obtain ⟨M, hM⟩ := HordCompactLatticeSupport109.finite_translates_on_tangential_box k psi hcs
    (‖p‖ + 1) (by positivity)
  exact ⟨M, fun q hq m hm => hM q (coord_le_of_mem_ball hq) m hm⟩

/-- Pointwise: a `finsum` whose terms vanish off `indexBox M` is the finite sum over it. -/
theorem finsum_eq_sum_indexBox {k : ℕ} {psi : KWTargetPerturbation.Point → ℝ} {M : ℕ}
    {q : KWTargetPerturbation.Point}
    (h : ∀ m : Fin 3 → ℤ, m ∉ indexBox M → psi (q + tau k m) = 0) :
    (∑ᶠ m : Fin 3 → ℤ, psi (q + tau k m)) = ∑ m ∈ indexBox M, psi (q + tau k m) := by
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hmM
  exact (Function.mem_support.mp hm) (h m (by simpa using hmM))

/-- Open-neighbourhood finite-sum identity (before any differentiation). -/
theorem eventuallyEq_finsum_sum (k : ℕ) (psi : KWTargetPerturbation.Point → ℝ) (M : ℕ)
    (p : KWTargetPerturbation.Point)
    (hM : ∀ q ∈ Metric.ball p 1, ∀ m : Fin 3 → ℤ, m ∉ indexBox M → psi (q + tau k m) = 0) :
    (fun q : KWTargetPerturbation.Point => ∑ᶠ m : Fin 3 → ℤ, psi (q + tau k m)) =ᶠ[nhds p]
      fun q => ∑ m ∈ indexBox M, psi (q + tau k m) := by
  filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq
  exact finsum_eq_sum_indexBox (hM q hq)

theorem contDiff_translate (k : ℕ) (psi : KWTargetPerturbation.Point → ℝ)
    (hpsi : ContDiff ℝ ∞ psi) (m : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (fun q : KWTargetPerturbation.Point => psi (q + tau k m)) :=
  hpsi.comp (contDiff_id.add contDiff_const)

/-- Clause 1: global smoothness. -/
theorem periodization_contDiff (k : ℕ) (psi : KWTargetPerturbation.Point → ℝ)
    (hpsi : ContDiff ℝ ∞ psi) (hcs : HasCompactSupport psi) :
    ContDiff ℝ ∞ (fun q : KWTargetPerturbation.Point => ∑ᶠ m : Fin 3 → ℤ, psi (q + tau k m)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨M, hM⟩ := local_finite_support k psi hcs p
  have hG : ContDiff ℝ ∞ (fun q : KWTargetPerturbation.Point =>
      ∑ m ∈ indexBox M, psi (q + tau k m)) :=
    ContDiff.sum fun m _ => contDiff_translate k psi hpsi m
  exact hG.contDiffAt.congr_of_eventuallyEq (eventuallyEq_finsum_sum k psi M p hM)

/-- Clause 2: exact periodicity, by the reindexing `m ↦ m + n` (no finite support needed). -/
theorem periodization_periodic (k : ℕ) (psi : KWTargetPerturbation.Point → ℝ)
    (n : Fin 3 → ℤ) (p : KWTargetPerturbation.Point) :
    (∑ᶠ m : Fin 3 → ℤ, psi (p - tau k n + tau k m)) =
      ∑ᶠ m : Fin 3 → ℤ, psi (p + tau k m) := by
  have h := finsum_comp_equiv (Equiv.addRight n)
    (f := fun m : Fin 3 → ℤ => psi (p - tau k n + tau k m))
  refine Eq.trans h.symm ?_
  apply finsum_congr
  intro m
  simp only [Equiv.coe_addRight, tau_add]
  congr 1
  abel

/-- A translate that vanishes on `ball p 1` has zero derivative at `p`. -/
theorem fderiv_translate_eq_zero (k : ℕ) (psi : KWTargetPerturbation.Point → ℝ)
    (p : KWTargetPerturbation.Point) (m : Fin 3 → ℤ)
    (hz : ∀ q ∈ Metric.ball p 1, psi (q + tau k m) = 0) :
    fderiv ℝ psi (p + tau k m) = 0 := by
  have hev : (fun q : KWTargetPerturbation.Point => psi (q + tau k m)) =ᶠ[nhds p]
      fun _ => (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds p one_pos] with q hq
    exact hz q hq
  have h := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right, fderiv_const_apply (𝕜 := ℝ)] at h
  exact h

/-- Clause 3: the four coordinate derivatives, read off the local finite sum. -/
theorem periodization_fderiv (k : ℕ) (psi : KWTargetPerturbation.Point → ℝ)
    (hpsi : ContDiff ℝ ∞ psi) (hcs : HasCompactSupport psi)
    (i : Fin 4) (p : KWTargetPerturbation.Point) :
    fderiv ℝ (fun q : KWTargetPerturbation.Point =>
        ∑ᶠ m : Fin 3 → ℤ, psi (q + tau k m)) p (Pi.single i (1 : ℝ)) =
      ∑ᶠ m : Fin 3 → ℤ, fderiv ℝ psi (p + tau k m) (Pi.single i (1 : ℝ)) := by
  obtain ⟨M, hM⟩ := local_finite_support k psi hcs p
  have hdiff : Differentiable ℝ psi := hpsi.differentiable (by simp)
  rw [(eventuallyEq_finsum_sum k psi M p hM).fderiv_eq,
    fderiv_sum (A := fun (m : Fin 3 → ℤ) (q : KWTargetPerturbation.Point) => psi (q + tau k m))
      (fun m _ => (differentiableAt_comp_add_right _).2 (hdiff _))]
  rw [ContinuousLinearMap.sum_apply]
  simp only [fderiv_comp_add_right]
  symm
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hmM
  apply Function.mem_support.mp hm
  have hm' : m ∉ indexBox M := by simpa using hmM
  rw [fderiv_translate_eq_zero k psi p m (fun q hq => hM q hq m hm')]
  rfl

/-- Clause 4: closed height guard, with `eps = δ / 2` for the accepted margin `δ`. -/
theorem periodization_height_guard (k : ℕ) (psi : KWTargetPerturbation.Point → ℝ)
    (hcs : HasCompactSupport psi) (hsub : tsupport psi ⊆ KWMW272.Slab) :
    ∃ eps : ℝ, 0 < eps ∧ eps < 2 ∧
      ∀ p : KWTargetPerturbation.Point,
        (p 3 ≤ eps ∨ 4 - eps ≤ p 3) →
          (∑ᶠ m : Fin 3 → ℤ, psi (p + tau k m)) = 0 := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := compact_slab_height_margin hcs.isCompact hsub
  refine ⟨δ / 2, by linarith, by linarith, fun p hp => ?_⟩
  apply finsum_eq_zero_of_forall_eq_zero
  intro m
  apply image_eq_zero_of_nmem_tsupport
  intro hm
  have h3 : (p + tau k m) 3 = p 3 := by simp [tau_three]
  obtain ⟨hlo, hhi⟩ := hδ _ hm
  rw [h3] at hlo hhi
  rcases hp with hp | hp <;> linarith

theorem smooth_lattice_periodization (k : ℕ)
    (psi : KWTargetPerturbation.Point → ℝ) (hpsi : ContDiff ℝ ∞ psi)
    (hcs : HasCompactSupport psi) (hsub : tsupport psi ⊆ KWMW272.Slab) :
    ContDiff ℝ ∞ (fun q : KWTargetPerturbation.Point =>
        ∑ᶠ m : Fin 3 → ℤ, psi (q + tau k m)) ∧
    (∀ (n : Fin 3 → ℤ) (p : KWTargetPerturbation.Point),
      (∑ᶠ m : Fin 3 → ℤ, psi (p - tau k n + tau k m)) =
        ∑ᶠ m : Fin 3 → ℤ, psi (p + tau k m)) ∧
    (∀ (i : Fin 4) (p : KWTargetPerturbation.Point),
      fderiv ℝ (fun q : KWTargetPerturbation.Point =>
        ∑ᶠ m : Fin 3 → ℤ, psi (q + tau k m)) p (Pi.single i (1 : ℝ)) =
        ∑ᶠ m : Fin 3 → ℤ,
          fderiv ℝ psi (p + tau k m) (Pi.single i (1 : ℝ))) ∧
    (∃ eps : ℝ, 0 < eps ∧ eps < 2 ∧
      ∀ p : KWTargetPerturbation.Point,
        (p 3 ≤ eps ∨ 4 - eps ≤ p 3) →
          (∑ᶠ m : Fin 3 → ℤ, psi (p + tau k m)) = 0) :=
  ⟨periodization_contDiff k psi hpsi hcs,
   fun n p => periodization_periodic k psi n p,
   fun i p => periodization_fderiv k psi hpsi hcs i p,
   periodization_height_guard k psi hcs hsub⟩

end HordSmoothLatticePeriodization109
