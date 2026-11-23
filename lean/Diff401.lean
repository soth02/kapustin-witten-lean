import Chart401
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
/-! Job 401, route (A) derivative stage on the open chart cube: the pointwise limit of the weighted fields
of an `hmuNorm`-Cauchy sequence is differentiable on `Q0box` (Frechet derivatives converge uniformly on
each `Q0box ∩ {delta < r}`). Seam matching of `lift` on `Slab`, the Hoelder bounds of the limit and the
limit representative in `MState k` are NOT addressed; `HmuQBanach` is NOT discharged. -/
noncomputable section
open scoped Classical Topology
open Filter Set
set_option linter.unusedSectionVars false

namespace KWHmu401
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370 KWFmu387 KWHmu396

/-- The part of the chart cube where the boundary defining function exceeds `delta`. -/
def Sd (k : ℕ) (δ : ℝ) : Set Point := Q0box k ∩ {p | δ < rS (p 3)}

theorem Sd_open (k : ℕ) (δ : ℝ) : IsOpen (Sd k δ) :=
  (KWMW268Seam.Q0box_open k).inter
    (isOpen_lt continuous_const ((rS_contDiff (n := 0)).continuous.comp (continuous_apply 3)))

theorem PhiF_diff {k : ℕ} {mu : ℝ} (x : HmuQ k mu) {p : Point} (hp : p ∈ Q0box k) :
    DifferentiableAt ℝ (PhiF k mu x) p := by
  obtain ⟨v, rfl⟩ := mkH_surj x
  have hv : (v : MState k) ∈ HmuS k mu := v.2
  rw [PhiF_mk]
  exact (hv.2.1 p hp).differentiableAt ((KWMW268Seam.Q0box_open k).mem_nhds hp)

theorem fderiv_PhiF_sub {k : ℕ} {mu : ℝ} (x y : HmuQ k mu) {p : Point} (hp : p ∈ Q0box k) :
    fderiv ℝ (PhiF k mu x) p - fderiv ℝ (PhiF k mu y) p = fderiv ℝ (PhiF k mu (x - y)) p := by
  have e : PhiF k mu (x - y) = PhiF k mu x - PhiF k mu y := funext fun q => (PhiF_sub x y q).symm
  rw [e]
  exact ((PhiF_diff x hp).hasFDerivAt.sub (PhiF_diff y hp).hasFDerivAt).fderiv.symm

theorem opNorm_le_sum (L : Point →L[ℝ] St) : ‖L‖ ≤ ∑ i : Fin 4, ‖L (Pi.single i 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun h => ?_
  have e : h = ∑ i : Fin 4, h i • (Pi.single i (1:ℝ) : Point) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc ‖L h‖ = ‖∑ i : Fin 4, h i • L (Pi.single i 1)‖ := by
          conv_lhs => rw [e]
          rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ i : Fin 4, ‖h i • L (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖h‖ * ‖L (Pi.single i 1)‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm h i) (norm_nonneg _)
    _ = (∑ i : Fin 4, ‖L (Pi.single i 1)‖) * ‖h‖ := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem fderiv_PhiF_le {k : ℕ} {mu δ : ℝ} (x : HmuQ k mu) {p : Point} (hp : p ∈ Sd k δ) (hδ : 0 < δ) :
    ‖fderiv ℝ (PhiF k mu x) p‖ ≤ (4 / δ) * ‖x‖ := by
  refine (opNorm_le_sum _).trans ?_
  have hpr : δ < rS (p 3) := hp.2
  have hr : 0 < rS (p 3) := hδ.trans hpr
  have h1 : ∀ i : Fin 4, ‖fderiv ℝ (PhiF k mu x) p (Pi.single i 1)‖ ≤ ‖x‖ / δ := by
    intro i
    have h := PhiD_le i x hp.1
    simp only [PhiD, norm_smul, Real.norm_eq_abs, abs_of_pos hr] at h
    rw [le_div_iff₀ hδ]
    calc _ ≤ ‖fderiv ℝ (PhiF k mu x) p (Pi.single i 1)‖ * rS (p 3) :=
          mul_le_mul_of_nonneg_left hpr.le (norm_nonneg _)
      _ ≤ ‖x‖ := by rw [mul_comm]; exact h
  calc _ ≤ ∑ _i : Fin 4, ‖x‖ / δ := Finset.sum_le_sum fun i _ => h1 i
    _ = (4 / δ) * ‖x‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Generic uniform-limit step with a constant `K`, any complete normed target, any set `s`. -/
theorem unif_limit {k : ℕ} {mu : ℝ} {W : Type*} [NormedAddCommGroup W] [CompleteSpace W]
    {s : Set Point} {K : ℝ} (Phi : HmuQ k mu → Point → W)
    (hsub : ∀ x y, ∀ p ∈ s, Phi x p - Phi y p = Phi (x - y) p)
    (hb : ∀ x, ∀ p ∈ s, ‖Phi x p‖ ≤ K * ‖x‖) (hK : 0 ≤ K) (u : ℕ → HmuQ k mu) (hu : CauchySeq u) :
    ∃ G : Point → W, TendstoUniformlyOn (fun n => Phi (u n)) G atTop s := by
  have hU : UniformCauchySeqOn (fun n => Phi (u n)) atTop s := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / (K + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn p hp => ?_⟩
    rw [dist_eq_norm, hsub _ _ p hp]
    have h2 : ‖u m - u n‖ < ε / (K + 1) := by rw [← dist_eq_norm]; exact hN m hm n hn
    calc ‖Phi (u m - u n) p‖ ≤ K * ‖u m - u n‖ := hb _ p hp
      _ ≤ (K + 1) * ‖u m - u n‖ := by nlinarith [norm_nonneg (u m - u n)]
      _ < (K + 1) * (ε / (K + 1)) := by apply mul_lt_mul_of_pos_left h2; linarith
      _ = ε := by field_simp
  have h1 : ∀ p ∈ s, ∃ g, Tendsto (fun n => Phi (u n) p) atTop (𝓝 g) :=
    fun p hp => cauchySeq_tendsto_of_complete (hU.cauchySeq hp)
  choose! G hG using h1
  exact ⟨G, hU.tendstoUniformlyOn_of_tendsto hG⟩

/-- (R-A derivative stage) the pointwise chart limit `F` of the weighted fields of a Cauchy sequence of
`H_mu` classes is differentiable on the open chart cube `Q0box` (first clause of `HmuG` for the limit). -/
theorem limit_differentiableOn {k : ℕ} {mu : ℝ} (u : ℕ → HmuQ k mu) (hu : CauchySeq u) (F : Point → St)
    (hF : ∀ p ∈ Q0box k, Tendsto (fun n => PhiF k mu (u n) p) atTop (𝓝 (F p))) :
    DifferentiableOn ℝ F (Q0box k) := by
  intro p hp
  have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
  have hδ : 0 < rS (p 3) / 2 := by positivity
  have hpS : p ∈ Sd k (rS (p 3) / 2) := ⟨hp, show rS (p 3) / 2 < rS (p 3) by linarith⟩
  obtain ⟨G, hG⟩ := unif_limit (s := Sd k (rS (p 3) / 2)) (K := 4 / (rS (p 3) / 2))
    (fun x q => fderiv ℝ (PhiF k mu x) q) (fun x y q hq => fderiv_PhiF_sub x y hq.1)
    (fun x q hq => fderiv_PhiF_le x hq hδ) (by positivity) u hu
  exact (hasFDerivAt_of_tendstoUniformlyOn (Sd_open k _) hG
    (fun n q hq => (PhiF_diff (u n) hq.1).hasFDerivAt) (fun q hq => hF q hq.1) hpS).differentiableAt.differentiableWithinAt

/-- Combined chart statement: every Cauchy sequence of `H_mu` classes has a uniform chart limit `F` of its
weighted fields on `Q0box`, and `F` is differentiable on `Q0box`. -/
theorem chart_limit_differentiable {k : ℕ} {mu : ℝ} (u : ℕ → HmuQ k mu) (hu : CauchySeq u) :
    ∃ F : Point → St, TendstoUniformlyOn (fun n => PhiF k mu (u n)) F atTop (Q0box k) ∧
      DifferentiableOn ℝ F (Q0box k) := by
  obtain ⟨F, hF⟩ := (chart_limits u hu).1
  exact ⟨F, hF, limit_differentiableOn u hu F fun p hp => hF.tendsto_at hp⟩

end KWHmu401
