import Quot387
/-! Job 387 (c): completeness of the quotient carrier `FmuQ` (given `CompleteSpace E`). Pointwise limit of
representatives on `proj (Q0box)`, uniform sup/Hoelder bounds by `le_of_tendsto`. -/
noncomputable section
open Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false

namespace KWFmu387
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {gamma mu : ℝ}

theorem wt_sub (k : ℕ) (mu : ℝ) (f g : MPt k → E) : wt k mu (f - g) = wt k mu f - wt k mu g := by
  funext p; simp only [wt, map_sub, Pi.sub_apply, smul_sub]

theorem wt_apply_le (g : FmuSub k E gamma mu) {p : Point} (hp : p ∈ Q0box k) :
    ‖wt k mu (g : MPt k → E) p‖ ≤ ‖mkQ' k E gamma mu g‖ := by
  obtain ⟨C, hC, hb⟩ : (g : MPt k → E) ∈ FmuG k E gamma mu := g.2
  rw [norm_mk]; unfold fmuNorm c0Norm
  exact (le_ciSup (supQ_bdd hb) (⟨p, hp⟩ : Q0box k)).trans (le_add_of_nonneg_right (holQ_nonneg _ _ _))

theorem wt_pair_le (g : FmuSub k E gamma mu) (x : PairS k) :
    ‖wt k mu (g : MPt k → E) x.1.1 - wt k mu (g : MPt k → E) x.1.2‖ / (dist x.1.1 x.1.2 / rS (x.1.1 3)) ^ gamma
      ≤ ‖mkQ' k E gamma mu g‖ := by
  obtain ⟨C, hC, hb⟩ : (g : MPt k → E) ∈ FmuG k E gamma mu := g.2
  rw [norm_mk]; unfold fmuNorm c0Norm
  exact (le_ciSup (holQ_bdd hC hb) x).trans (le_add_of_nonneg_left (supQ_nonneg _ _))

/-- (c) `F_mu` (quotient carrier) is complete whenever `E` is. -/
theorem fmuQ_complete [CompleteSpace E] : CompleteSpace (FmuQ k E gamma mu) := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose f hf using fun n => mkQ'_surj (u n)
  have hd : ∀ n m, u n - u m = mkQ' k E gamma mu (f n - f m) := fun n m => by rw [map_sub, hf, hf]
  have hW : ∀ p ∈ Q0box k, 0 < rS (p 3) ^ (-(mu - 1)) := fun p hp =>
    Real.rpow_pos_of_pos (rS_pos hp.2.1 hp.2.2) _
  have hTV : ∀ p (hp : p ∈ Q0box k) (g : MPt k → E), TV k E g p = g (proj k p (Q0box_y hp)) := fun p hp g => by
    simp only [TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]
  have hdiff : ∀ n m p, p ∈ Q0box k →
      ‖wt k mu (f n : MPt k → E) p - wt k mu (f m : MPt k → E) p‖ ≤ dist (u n) (u m) := by
    intro n m p hp
    have h1 := wt_apply_le (f n - f m) hp
    rwa [← hd, ← dist_eq_norm, Submodule.coe_sub, wt_sub, Pi.sub_apply] at h1
  have hcs : ∀ p (hp : p ∈ Q0box k), CauchySeq (fun n => (f n : MPt k → E) (proj k p (Q0box_y hp))) := by
    intro p hp
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (rS (p 3) ^ (-(mu - 1)) * ε) (mul_pos (hW p hp) hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hdiff m n p hp
    simp only [wt, hTV p hp, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hW p hp)] at h1
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (h1.trans_lt (hN m hm n hn)) (hW p hp).le
  set h : MPt k → E := fun m => limUnder atTop (fun n => (f n : MPt k → E) m) with hh
  have hlim : ∀ p (hp : p ∈ Q0box k),
      Tendsto (fun n => wt k mu (f n : MPt k → E) p) atTop (𝓝 (wt k mu h p)) := by
    intro p hp
    have t := (hcs p hp).tendsto_limUnder
    simp only [wt, hTV p hp]
    exact t.const_smul _
  have hbound : ∀ ε > 0, ∃ N, ∀ n ≥ N, C0Bound k gamma ε (wt k mu (f n : MPt k → E) - wt k mu h) := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn => ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩⟩
    · have t : Tendsto (fun m => ‖wt k mu (f n : MPt k → E) p - wt k mu (f m : MPt k → E) p‖) atTop
          (𝓝 ‖(wt k mu (f n : MPt k → E) - wt k mu h) p‖) := ((hlim p hp).const_sub _).norm
      exact le_of_tendsto t (eventually_atTop.2 ⟨N, fun m hm => (hdiff n m p hp).trans (hN n hn m hm).le⟩)
    · by_cases hpq' : p = q
      · subst hpq'; rw [sub_self, norm_zero]
        exact mul_nonneg hε.le (Real.rpow_nonneg (div_nonneg dist_nonneg (rS_pos hp.2.1 hp.2.2).le) _)
      have hρ : 0 < (dist p q / rS (p 3)) ^ gamma :=
        Real.rpow_pos_of_pos (div_pos (dist_pos.2 hpq') (rS_pos hp.2.1 hp.2.2)) _
      have t : Tendsto (fun m => ‖(wt k mu (f n : MPt k → E) p - wt k mu (f m : MPt k → E) p) -
          (wt k mu (f n : MPt k → E) q - wt k mu (f m : MPt k → E) q)‖) atTop
          (𝓝 ‖(wt k mu (f n : MPt k → E) - wt k mu h) p - (wt k mu (f n : MPt k → E) - wt k mu h) q‖) := by
        simp only [Pi.sub_apply]
        exact (((hlim p hp).const_sub _).sub ((hlim q hq).const_sub _)).norm
      refine le_of_tendsto t (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
      have h1 := wt_pair_le (f n - f m) ⟨(p, q), hp, hq, hpq⟩
      rw [← hd, ← dist_eq_norm (u n) (u m), Submodule.coe_sub, wt_sub] at h1
      dsimp only at h1
      simp only [Pi.sub_apply] at h1
      rw [div_le_iff₀ hρ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hN n hn m hm).le hρ.le)
  obtain ⟨N1, hN1⟩ := hbound 1 one_pos
  obtain ⟨C, hC, hb⟩ : (f N1 : MPt k → E) ∈ FmuG k E gamma mu := (f N1).2
  have hmem : h ∈ FmuG k E gamma mu := by
    refine ⟨C + |(-1 : ℝ)| * 1, add_nonneg hC (by positivity), ?_⟩
    have e : wt k mu h = wt k mu (f N1 : MPt k → E) +
        (-1 : ℝ) • (wt k mu (f N1 : MPt k → E) - wt k mu h) := by
      rw [neg_one_smul, neg_sub]; abel
    rw [e]; exact C0Bound_add hb (C0Bound_smul (-1) (hN1 N1 le_rfl))
  refine ⟨mkQ' k E gamma mu ⟨h, hmem⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hbound (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← hf n, ← map_sub, norm_mk, Submodule.coe_sub, Submodule.coe_mk]
  unfold fmuNorm c0Norm
  rw [wt_sub]
  have h1 := supQ_le (by positivity) (hN n hn)
  have h2 := holQ_le (by positivity) (hN n hn)
  linarith

/-- (c) The named target, discharged. -/
theorem fmuQBanach (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (gamma mu : ℝ) :
    FmuQBanach k E gamma mu := fun _ => fmuQ_complete

end KWFmu387
