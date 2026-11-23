import Input3TorusIncrement
import Input3TorusMetric
import Input3PhysicalActionSplit

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel KWFprime255
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

noncomputable def nu (i : Fin 5) : ℝ := if i=0 then 3 else 4

/-- Size and moving-evaluation clauses for the actual cut-off physical matrix. -/
def NearEstimates (ζ : ℝ → ℝ) (A : ℝ) : Prop := 0 ≤ A ∧
  ∀ (j : Fin 5) (p q : Point), p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → rT p q ≠ 0 →
    ‖near ζ j p q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu j) ∧
    ∀ p' ∈ KWMW272.Slab, 0 < rT p p' → rT p p' ≤ (1/1024)*p 3 → 4*rT p p' ≤ rT p q →
      ‖near ζ j p q-near ζ j p' q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p p'/p 3)*(rT p q/p 3)^(-nu j-1)

/-- Bounds on the full matrix integral on each hard truncation. -/
def NearCancellation (ζ : ℝ → ℝ) (A : ℝ) : Prop := 0 ≤ A ∧
  ∀ (j : Fin 5) (p : Point), p ∈ KWMW272.Slab → ∀ e : ℝ, 0 < e →
    (∀ η : ℝ, 0 < η → η < 2 →
      ‖∫ q in {q | e*p 3 < rT p q ∧ η < q 3 ∧ q 3 < 4-η}, near ζ j p q ∂sourceMeasure‖ ≤ A) ∧
    ‖∫ q in {q | e*p 3 < rT p q}, near ζ j p q ∂sourceMeasure‖ ≤ A

theorem near_support {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) (p q : Point)
    (h : near ζ i p q ≠ 0) : rT p q ≠ 0 ∧ rT p q / p 3 < 1/32 := by
  constructor
  · intro hr
    exact h (by simp [near,physical,Guard,hr])
  · by_contra! he
    exact h (by simp [near,hζ.2.2.2 _ he])

def shellWeight (p : Point) (a R : ℝ) (q : Point) : ℝ :=
  (Ioc (0:ℝ) R).indicator (fun t => (p 3)^(-3:ℝ)*t^a) (rT p q/p 3)

theorem near_increment_bound {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A : ℝ}
    (hA : NearEstimates ζ A) (i : Fin 5) {H : Point → KWFmu370.St}
    (hc : ContinuousOn H KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 H) (hb : ChartBdd H)
    {p q : Point} (hp : p ∈ KWMW268.Q0box 0) (hq : q ∈ KWMW268.Q0box 0) :
    ‖applyKernel (near ζ i) H p q‖ ≤ (2*A*NN H)*shellWeight p (-4+1/3) (1/32) q := by
  obtain ⟨hN,hR⟩ := bounds hb
  have hy := pos3 hp
  let t := rT p q / p 3
  have ht0 : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) hy.le
  have hz : 0 ≤ shellWeight p (-4+1/3) (1/32) q :=
    indicator_nonneg (fun x _ => mul_nonneg (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (by
      exact le_of_lt ‹x ∈ Ioc (0:ℝ) (1/32)›.1) _)) _
  by_cases hk : near ζ i p q = 0
  · rw [applyKernel,hk,ContinuousLinearMap.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith [hA.1]) hN) hz
  obtain ⟨hn,hsmall⟩ := near_support hζ i p q hk
  have ht : 0 < t := div_pos (lt_of_le_of_ne (Real.sqrt_nonneg _) hn.symm) hy
  have hm : t ∈ Ioc (0:ℝ) (1/32) := ⟨ht,hsmall.le⟩
  have hhalf : rT p q ≤ p 3/2 := by
    have hh := (div_lt_iff₀ hy).mp hsmall
    linarith
  have HD := torus_increment hc hP hN hR (closed_of_Q hp) (closed_of_Q hq) hhalf
  rw [norm_sub_rev] at HD
  have hk1 := (hA.2 i p q hp.2 hq.2 hn).1
  have e : t^(-nu i) ≤ t^(-4:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge ht (by change t < 1/32 at hsmall; linarith)
    unfold nu; split_ifs <;> norm_num
  have hs : 0 ≤ A*(p 3)^(-3:ℝ) := mul_nonneg hA.1 (Real.rpow_nonneg hy.le _)
  have e1 := hk1.trans (mul_le_mul_of_nonneg_left e hs)
  have e2 := ((near ζ i p q).le_opNorm (H q-H p)).trans
    (mul_le_mul e1 HD (norm_nonneg _) (mul_nonneg hs (Real.rpow_nonneg ht.le _)))
  unfold shellWeight
  rw [indicator_of_mem hm,Real.rpow_add ht]
  exact e2.trans_eq (by dsimp [t]; ring)

end Input3Shell
