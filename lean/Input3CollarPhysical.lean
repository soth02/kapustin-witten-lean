import Input3CollarModes
import Input3SourceAction

open scoped BigOperators
open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3CollarPhysical

private theorem physical_bound (i : Fin 5) (p q : Point) (hp : p ∈ KWMW272.Slab) (hq : q ∈ KWMW272.Slab)
    (hne : p 3 ≠ q 3) (b : Input3SeparatedKernel.Lattice → ℝ) (hb : Summable b)
    (hB : ∀ n, N (Input3SeparatedKernel.coeff i (p 3) (q 3) n) ≤ b n) :
    ‖Input3PhysicalKernel.physical i p q‖ ≤ 24 * ∑' n, b n := by
  have hpos n := (N_nonneg _).trans (hB n)
  have hsum := tsum_nonneg hpos
  have hguard : Input3PhysicalKernel.Guard p q := ⟨hp,hq,(Input3PhysicalKernel.guard_iff _ _).2 (Or.inr hne)⟩
  have hj (k l : Fin 24) : ‖Input3PhysicalKernel.realRow i (Input3PhysicalKernel.disp p q) (p 3) (q 3) k l‖ ≤ ∑' n, b n := by
    let r := Input3PhysicalKernel.disp p q
    let a := fun n => (1/216:ℂ)*(ephase r n * Input3SeparatedKernel.coeff i (p 3) (q 3) n k l)
    have ha := Input3SeparatedKernel.entry_series i hp.1 hp.2 hq.1 hq.2 hne k l r
    have hdom n : ‖a n‖ ≤ b n := by
      dsimp [a]
      rw [norm_mul,norm_mul,Input3SeparatedKernel.phase_norm,one_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((Input3UniformModes.entry_le _ k l).trans (hB n))
      norm_num
    have hn : Summable (fun n => ‖a n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hb
    change |(Input3SeparatedKernel.kernel i (p 3) (q 3) r k l).re| ≤ _
    rw [←ha.tsum_eq]
    exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hdom hb))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [← KWXprimeU0.norm_flat (Input3PhysicalKernel.physical i p q u),Input3PhysicalKernel.flat_action _ _ _ hguard]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro k
  change ‖∑ l : Fin 24, Input3PhysicalKernel.realRow i (Input3PhysicalKernel.disp p q) (p 3) (q 3) k l *
      KWXprimeU0.flat u l‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 24, (∑' n, b n)*‖u‖ := by
      apply Finset.sum_le_sum
      intro l _
      rw [norm_mul]
      have hflat : ‖KWXprimeU0.flat u l‖ ≤ ‖u‖ := by
        rw [← KWXprimeU0.norm_flat u]; exact norm_le_pi_norm _ _
      exact mul_le_mul (hj k l) hflat (norm_nonneg _) hsum
    _ = _ := by simp; ring

theorem bounds (p : Point) (hp : p ∈ KWMW272.Slab) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 5) (q : Point), q ∈ KWMW272.Slab →
      (q 3 ≤ p 3/2 → ‖Input3PhysicalKernel.physical i p q‖ ≤ q 3*C) ∧
      ((4+p 3)/2 ≤ q 3 → ‖Input3PhysicalKernel.physical i p q‖ ≤ C) := by
  obtain ⟨b,hb,hb0,hlo,hhi⟩ := Input3CollarModes.envelope (p 3) hp.1 hp.2
  refine ⟨24*∑' n,b n,by have := tsum_nonneg hb0; positivity,?_⟩
  intro i q hq
  constructor
  · intro h
    have hh := physical_bound i p q hp hq (by linarith [hp.1]) (fun n => q 3*b n)
      (hb.mul_left _) (hlo i (q 3) hq.1 h)
    rw [tsum_mul_left] at hh
    linarith
  · intro h
    exact physical_bound i p q hp hq (by linarith [hp.2]) b hb (hhi i (q 3) h hq.2.le)

end Input3CollarPhysical
