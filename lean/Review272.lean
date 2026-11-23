import Seam272
/-! Review 272 (review-owned controls, not producer work).
R1 `lift_periodic`: the lift used by the new seam clause is `2 a k`-periodic in every tangential axis,
so `DifferentiableOn (lift k u) Slab` is a statement on `T^3 x (0,4)`, not on one chart cube.
R2 `wT_seam` / `wT_varies`: a tangentially VARYING periodic field `sin(pi x0 / a k) * hy(y)` satisfies the
new seam clause, so the clause does not force the tangential constancy of the producer's witnesses. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWMW272R
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

theorem three_ne (j : Fin 3) : (3 : Fin 4) ≠ Fin.castSucc j := by
  intro h
  have := Fin.castSucc_lt_last j
  rw [← h] at this
  exact absurd this (by decide)

theorem lift_periodic (k : ℕ) {V : Type*} [Zero V] (u : MPt k → V) (p : Point) (j : Fin 3) :
    lift k u (p + (Pi.single (Fin.castSucc j) (2 * a k) : Point)) = lift k u p := by
  have h3 : (p + (Pi.single (Fin.castSucc j) (2 * a k) : Point)) 3 = p 3 := by
    simp [Pi.single_apply, three_ne j]
  unfold lift
  split_ifs with h1 h2 h2
  · congr 1
    simp only [proj]
    refine Prod.ext (funext fun i => ?_) (Subtype.ext h3)
    rcases eq_or_ne i j with rfl | hij
    · simp [AddCircle.coe_add_period]
    · have : Fin.castSucc i ≠ Fin.castSucc j := fun h => hij (Fin.castSucc_injective _ h)
      simp [Pi.single_apply, this]
  · exact absurd (h3 ▸ h1) h2
  · exact absurd (h3.symm ▸ h2) h1
  · rfl

noncomputable def g (k : ℕ) (x : ℝ) : ℝ := Real.sin (Real.pi * x / a k)

theorem g_per (k : ℕ) : Function.Periodic (g k) (2 * a k) := by
  intro x
  have ha := (a_pos k).ne'
  simp only [g]
  rw [show Real.pi * (x + 2 * a k) / a k = Real.pi * x / a k + 2 * Real.pi by field_simp; ring]
  exact Real.sin_add_two_pi _

/-- Tangentially varying periodic field: `sin(pi x0 / a k) * hy(y)`. -/
noncomputable def wT (k : ℕ) : MState k := fun m => (g_per k).lift (m.1 0) • hy (m.2 : ℝ)

theorem lift_wT (k : ℕ) {p : Point} (hp : p 3 ∈ Icc (0:ℝ) 4) : lift k (wT k) p = g k (p 0) • hy (p 3) := by
  simp only [lift, dif_pos hp]
  rfl

theorem g_diff (k : ℕ) : Differentiable ℝ (g k) := by
  unfold g; fun_prop

theorem wT_seam (k : ℕ) : DifferentiableOn ℝ (lift k (wT k)) Slab := by
  intro p hp
  have h1 : DifferentiableAt ℝ (fun q : Point => g k (q 0)) p :=
    DifferentiableAt.comp (g := g k) (f := fun q : Point => q 0) p (g_diff k (p 0)) (differentiableAt_apply 0 p)
  have h2 : DifferentiableAt ℝ (fun q : Point => hy (q 3)) p :=
    DifferentiableAt.comp (g := hy) (f := fun q : Point => q 3) p ((hy_cd.differentiable (by norm_num)) (p 3))
      (differentiableAt_apply 3 p)
  exact (h1.smul h2).differentiableWithinAt.congr (fun q hq => lift_wT k ⟨hq.1.le, hq.2.le⟩)
    (lift_wT k ⟨hp.1.le, hp.2.le⟩)

noncomputable def q0 : Point := fun i => if i = 3 then 1 else 0
noncomputable def q1 (k : ℕ) : Point := fun i => if i = 3 then 1 else if i = 0 then a k / 2 else 0

theorem wT_varies (k : ℕ) : lift k (wT k) (q1 k) ≠ lift k (wT k) q0 := by
  have y0 : q0 3 ∈ Icc (0:ℝ) 4 := by simp [q0]
  have y1 : q1 k 3 ∈ Icc (0:ℝ) 4 := by simp [q1]
  have hb : b1 1 = 1 := b1.one_of_mem_closedBall (mem_closedBall_self (by norm_num [b1]))
  have ha := (a_pos k).ne'
  have e1 : g k (q1 k 0) = 1 := by
    have hq : q1 k 0 = a k / 2 := by simp [q1]
    simp only [g, hq]
    rw [show Real.pi * (a k / 2) / a k = Real.pi / 2 by field_simp; ring]
    exact Real.sin_pi_div_two
  have e0 : g k (q0 0) = 0 := by simp [g, q0]
  rw [lift_wT k y1, lift_wT k y0, e1, e0]
  have hq1 : q1 k 3 = 1 := by simp [q1]
  have hq0 : q0 3 = 1 := by simp [q0]
  rw [hq1, hq0]
  simp only [hy, hb, one_smul, zero_smul]
  exact s0_ne

end KWMW272R

#print axioms KWMW272R.lift_periodic
#print axioms KWMW272R.wT_seam
#print axioms KWMW272R.wT_varies
