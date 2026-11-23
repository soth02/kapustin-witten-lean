import OneSided419
/-! Job 419 controls. Generic height-profile witness `vW r phi = r(y)^μ • phi(y)` (272's `vH` shape with the
weight `r` as a parameter) lies in `HmuSW r` for every smooth weight positive on `(0,4)` and `≤ 4`.
(C1) at `r = rS1`, `phi = b3 • s0` (`= s0` on `2 ≤ y ≤ 4`): in `HmuS1 k μ` for all `k, μ`, NOT in `HmuS k (1/2)`.
(C2) at `r = 1` (floor weight dropped), `phi = b0 • s0` (`= s0` on `y ≤ 1/2`): in the mutant carrier, and the
consumer floor bound `WeightedHolderOn (Q0box ∩ {y ≤ 1}) (1/2) (1/3)` FAILS. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology

namespace KWOneSided419C
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419

theorem c0_of_profileW (r : ℝ → ℝ) (hr0 : ∀ y : ℝ, 0 < y → y < 4 → 0 < r y)
    (hr4 : ∀ y : ℝ, 0 ≤ y → y ≤ 4 → r y ≤ 4) (k : ℕ) (phi : ℝ → KWA1BackgroundInteraction.State)
    (hc : HasCompactSupport phi) (hd : ContDiff ℝ 1 phi) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C →
      ∀ F : Point → KWA1BackgroundInteraction.State, (∀ p ∈ Q0box k, F p = phi (p 3)) → C0BoundW r k (1/3) C F := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd le_rfl
  refine ⟨|B| + 4 * L, by positivity, fun C hC F hF => ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩⟩
  · rw [hF p hp]; have := hB (p 3); have := le_abs_self B; have : (0:ℝ) ≤ L := L.2; linarith
  · rw [hF p hp, hF q hq, ← dist_eq_norm]
    have hr : 0 < r (p 3) := hr0 _ hp.2.1 hp.2.2
    have hr4' : r (p 3) ≤ 4 := hr4 _ hp.2.1.le hp.2.2.le
    set x := dist p q / r (p 3) with hx
    have x0 : 0 ≤ x := div_nonneg dist_nonneg hr.le
    have x1 : x ≤ 1 := by rw [hx, div_le_one hr]; linarith
    have hxr : x ≤ x ^ (1/3 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' x0 x1 (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have hdist : dist p q = r (p 3) * x := by rw [hx]; field_simp
    have h1 : dist (phi (p 3)) (phi (q 3)) ≤ L * dist p q :=
      (hL.dist_le_mul (p 3) (q 3)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist p q 3) L.2)
    have hL0 : (0:ℝ) ≤ L := L.2
    have hxp : 0 ≤ x ^ (1/3 : ℝ) := Real.rpow_nonneg x0 _
    have h2 : (L : ℝ) * dist p q ≤ 4 * L * x ^ (1/3 : ℝ) := by
      rw [hdist]; nlinarith [mul_le_mul_of_nonneg_left hr4' (mul_nonneg hL0 x0)]
    have h3 : 4 * (L : ℝ) * x ^ (1/3 : ℝ) ≤ C * x ^ (1/3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by have := abs_nonneg B; linarith) hxp
    linarith

/-- The generic height-profile witness. -/
noncomputable def vW (r : ℝ → ℝ) (phi : ℝ → KWA1BackgroundInteraction.State) (k : ℕ) (mu : ℝ) : MState k :=
  fun m => r (m.2 : ℝ) ^ mu • phi (m.2 : ℝ)

theorem T_vW (r : ℝ → ℝ) (hr0 : ∀ y : ℝ, 0 < y → y < 4 → 0 < r y) (phi : ℝ → KWA1BackgroundInteraction.State)
    (k : ℕ) (mu : ℝ) {p : Point} (hp : p ∈ Q0box k) :
    (r (p 3)) ^ (-mu) • T268 k (vW r phi k mu) p = phi (p 3) := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]
  show r (p 3) ^ (-mu) • (r (p 3) ^ mu • phi (p 3)) = phi (p 3)
  have hr : 0 < r (p 3) := hr0 _ hp.2.1 hp.2.2
  rw [smul_smul, Real.rpow_neg hr.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr mu).ne', one_smul]

theorem T_vW_val (r : ℝ → ℝ) (phi : ℝ → KWA1BackgroundInteraction.State) (k : ℕ) (mu : ℝ) {p : Point}
    (hp : p ∈ Q0box k) : T268 k (vW r phi k mu) p = r (p 3) ^ mu • phi (p 3) := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]; rfl

noncomputable def kprofW (r : ℝ → ℝ) (phi : ℝ → KWA1BackgroundInteraction.State) (i : Fin 4) (y : ℝ) :
    KWA1BackgroundInteraction.State :=
  r y • fderiv ℝ phi y ((Pi.single i (1:ℝ) : Point) 3)

theorem phi_hasFDeriv (phi : ℝ → KWA1BackgroundInteraction.State) (hd : ContDiff ℝ 2 phi) (p : Point) :
    HasFDerivAt (fun q : Point => phi (q 3)) ((fderiv ℝ phi (p 3)).comp (ContinuousLinearMap.proj 3)) p := by
  have h1 : HasFDerivAt phi (fderiv ℝ phi (p 3)) (p 3) := ((hd.differentiable (by norm_num)) (p 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Point => q 3) (ContinuousLinearMap.proj 3 : Point →L[ℝ] ℝ) p := hasFDerivAt_apply 3 p
  exact h1.comp p h2

/-- Generic witness membership (272 `vH_in_HmuS` with the weight as a parameter). -/
theorem vW_in_HmuSW (r : ℝ → ℝ) (hrc : ContDiff ℝ 1 r) (hr0 : ∀ y : ℝ, 0 < y → y < 4 → 0 < r y)
    (hr4 : ∀ y : ℝ, 0 ≤ y → y ≤ 4 → r y ≤ 4) (phi : ℝ → KWA1BackgroundInteraction.State)
    (hcs : HasCompactSupport phi) (hd : ContDiff ℝ 2 phi) (k : ℕ) (mu : ℝ) :
    vW r phi k mu ∈ HmuSW r k mu := by
  have hF : ∀ p ∈ Q0box k, (fun p : Point => (r (p 3)) ^ (-mu) • T268 k (vW r phi k mu) p) p = phi (p 3) :=
    fun p hp => T_vW r hr0 phi k mu hp
  have hev : ∀ p ∈ Q0box k, (fun p : Point => (r (p 3)) ^ (-mu) • T268 k (vW r phi k mu) p) =ᶠ[𝓝 p]
      (fun q : Point => phi (q 3)) :=
    fun p hp => Filter.eventually_of_mem ((KWMW268Seam.Q0box_open k).mem_nhds hp) fun q hq => hF q hq
  refine ⟨?_, ?_⟩
  · intro p hp
    have hrp : 0 < r (p 3) := hr0 _ hp.1 hp.2
    have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
    have hb : DifferentiableAt ℝ r (p 3) := hrc.differentiable le_rfl (p 3)
    have hr1 : DifferentiableAt ℝ (fun q : Point => r (q 3)) p :=
      DifferentiableAt.comp (g := r) (f := fun q : Point => q 3) p hb ha
    have hr2 : DifferentiableAt ℝ (fun q : Point => r (q 3) ^ mu) p := hr1.rpow_const (Or.inl hrp.ne')
    have hh : DifferentiableAt ℝ (fun q : Point => phi (q 3)) p :=
      DifferentiableAt.comp (g := phi) (f := fun q : Point => q 3) p ((hd.differentiable (by norm_num)) (p 3)) ha
    have hdiff : DifferentiableAt ℝ (fun q : Point => r (q 3) ^ mu • phi (q 3)) p := hr2.smul hh
    refine hdiff.differentiableWithinAt.congr (fun q hq => ?_) ?_
    · simp only [lift, dif_pos (show q 3 ∈ Icc (0:ℝ) 4 from ⟨hq.1.le, hq.2.le⟩)]; rfl
    · simp only [lift, dif_pos (show p 3 ∈ Icc (0:ℝ) 4 from ⟨hp.1.le, hp.2.le⟩)]; rfl
  · simp only [HmuGW, Set.mem_setOf_eq]
    refine ⟨fun p hp => ?_, ?_⟩
    · have ha : DifferentiableAt ℝ (fun q : Point => q 3) p := differentiableAt_apply 3 p
      have hh : DifferentiableAt ℝ (fun q : Point => phi (q 3)) p :=
        DifferentiableAt.comp (g := phi) (f := fun q : Point => q 3) p ((hd.differentiable (by norm_num)) (p 3)) ha
      exact hh.differentiableWithinAt.congr (fun q hq => hF q hq) (hF p hp)
    have kcd : ∀ i : Fin 4, ContDiff ℝ 1 (kprofW r phi i) := fun i =>
      hrc.smul ((hd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
    have kcs : ∀ i : Fin 4, HasCompactSupport (kprofW r phi i) := fun i => by
      apply HasCompactSupport.mono (hcs.fderiv (𝕜 := ℝ))
      intro y hy0 h0
      exact hy0 (by simp only [kprofW]; rw [h0]; simp)
    obtain ⟨C0, hC0, hC0b⟩ := c0_of_profileW r hr0 hr4 k phi hcs (hd.of_le (by norm_num))
    choose Ci hCi0 hCib using fun i : Fin 4 => c0_of_profileW r hr0 hr4 k (kprofW r phi i) (kcs i) (kcd i)
    have hsum : ∀ i, Ci i ≤ ∑ j, Ci j := fun i =>
      Finset.single_le_sum (fun j _ => hCi0 j) (Finset.mem_univ i)
    have hS : 0 ≤ ∑ j, Ci j := Finset.sum_nonneg fun j _ => hCi0 j
    refine ⟨C0 + ∑ j, Ci j, by linarith, hC0b _ (by linarith) _ hF, fun i => hCib i _ (by linarith [hsum i]) _ ?_⟩
    intro p hp
    rw [(hev p hp).fderiv_eq, (phi_hasFDeriv phi hd p).fderiv]
    rfl

/-! ## unboundedness of `δ^(-1/2)` -/

theorem small_delta {m : ℝ} (hm : 0 < m) (C : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ C < δ ^ (-(1/2 : ℝ)) * m := by
  set D := |C| + 1 with hD
  have hD0 : 0 < D := by positivity
  set δ := min (1/2) ((m / D) ^ 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ, hδ0, min_le_left _ _, ?_⟩
  have hs : Real.sqrt δ ≤ m / D := by
    calc Real.sqrt δ ≤ Real.sqrt ((m / D) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = m / D := Real.sqrt_sq (by positivity)
  have hsp : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ0
  rw [Real.rpow_neg hδ0.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div, lt_div_iff₀ hsp]
  have h1 : D * Real.sqrt δ ≤ m := by
    calc D * Real.sqrt δ ≤ D * (m / D) := mul_le_mul_of_nonneg_left hs hD0.le
      _ = m := by field_simp
  have h2 : C ≤ |C| := le_abs_self C
  nlinarith

/-- A point at height `t` on the chart axis. -/
noncomputable def pt (t : ℝ) : Point := fun i => if i = 3 then t else 0

theorem pt_3 (t : ℝ) : pt t 3 = t := by simp [pt]

theorem pt_mem (k : ℕ) {t : ℝ} (h0 : 0 < t) (h4 : t < 4) : pt t ∈ Q0box k := by
  have ha := a_pos k
  refine ⟨fun j => ?_, by rw [pt_3]; exact h0, by rw [pt_3]; exact h4⟩
  fin_cases j <;> simp [pt] <;> first | exact ha | (constructor <;> linarith) | linarith

/-! ## (C1) the primed space is strictly larger at the ceiling -/

noncomputable def b3 : ContDiffBump (3 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def phi3 (y : ℝ) : KWA1BackgroundInteraction.State := b3 y • s0

/-- The C1 field: `rS1(y)^μ b3(y) s0`, equal to `s0` on `2 ≤ y ≤ 4` (a height-only field alive at the ceiling). -/
noncomputable def vC1 (k : ℕ) (mu : ℝ) : MState k := vW rS1 phi3 k mu

theorem rS1_hr0 : ∀ y : ℝ, 0 < y → y < 4 → 0 < rS1 y := fun _ h _ => rS1_pos h

theorem vC1_in_HmuS1 (k : ℕ) (mu : ℝ) : vC1 k mu ∈ HmuS1 k mu :=
  vW_in_HmuSW rS1 rS1_contDiff rS1_hr0 (fun _ h0 h4 => rS1_le4 h0 h4) phi3
    b3.hasCompactSupport.smul_right (b3.contDiff.smul contDiff_const) k mu

theorem vC1_val (k : ℕ) (mu : ℝ) {t : ℝ} (h2 : 2 ≤ t) (h4 : t < 4) : T268 k (vC1 k mu) (pt t) = s0 := by
  rw [vC1, T_vW_val _ _ k mu (pt_mem k (by linarith) h4), pt_3, rS1_hi h2, Real.one_rpow, one_smul, phi3,
    b3.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> norm_num [b3] <;> linarith),
    one_smul]

/-- C1 (compiled): the C1 field is NOT in the two-sided `HmuS k (1/2)` (value bound fails as `y → 4`). -/
theorem vC1_not_HmuS (k : ℕ) : vC1 k (1/2) ∉ HmuS k (1/2) := by
  intro h
  rw [← HmuSW_rS] at h
  have h' := h.2
  simp only [HmuGW, Set.mem_setOf_eq] at h'
  obtain ⟨_, C, _, ⟨h1, _⟩, _⟩ := h'
  obtain ⟨δ, hδ0, hδ1, hC⟩ := small_delta (norm_pos_iff.2 s0_ne) C
  have hp := pt_mem k (t := 4 - δ) (by linarith) (by linarith)
  have hv := h1 _ hp
  dsimp only at hv
  rw [vC1_val k (1/2) (by linarith) (by linarith), pt_3, rS_hi (by linarith), norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith : (0:ℝ) < 4 - (4 - δ)) _),
    show (4:ℝ) - (4 - δ) = δ by ring] at hv
  linarith

/-- C1 headline: `HmuS1 k (1/2) ⊄ HmuS k (1/2)`. -/
theorem HmuS1_not_sub (k : ℕ) : ¬ HmuS1 k (1/2) ⊆ HmuS k (1/2) :=
  fun hs => vC1_not_HmuS k (hs (vC1_in_HmuS1 k (1/2)))

/-! ## (C2) dropping the floor weight (`r := 1`) admits a floor-singular field -/

noncomputable def b0 : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def phi0 (y : ℝ) : KWA1BackgroundInteraction.State := b0 y • s0

noncomputable def vC2 (k : ℕ) (mu : ℝ) : MState k := vW (fun _ => 1) phi0 k mu

theorem vC2_in_mutant (k : ℕ) (mu : ℝ) : vC2 k mu ∈ HmuSW (fun _ => 1) k mu :=
  vW_in_HmuSW (fun _ => 1) contDiff_const (fun _ _ _ => one_pos) (fun _ _ _ => by norm_num) phi0
    b0.hasCompactSupport.smul_right (b0.contDiff.smul contDiff_const) k mu

theorem vC2_val (k : ℕ) (mu : ℝ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/2) : T268 k (vC2 k mu) (pt t) = s0 := by
  rw [vC2, T_vW_val _ _ k mu (pt_mem k h0 (by linarith)), pt_3, Real.one_rpow, one_smul, phi0,
    b0.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> norm_num [b0] <;> linarith),
    one_smul]

/-- C2 (compiled negation of the floor bound): the consumer read fails for the weight-1 mutant. -/
theorem c2_floor_fails (k : ℕ) :
    ¬ KWA3HolderSpace.WeightedHolderOn (Q0box k ∩ {p : Point | p 3 ≤ 1}) (1/2) (1/3) (T268 k (vC2 k (1/2))) := by
  rintro ⟨C, _, h1, _⟩
  obtain ⟨δ, hδ0, hδ1, hC⟩ := small_delta (norm_pos_iff.2 s0_ne) C
  have hp : pt δ ∈ Q0box k ∩ {p : Point | p 3 ≤ 1} :=
    ⟨pt_mem k hδ0 (by linarith), by show pt δ 3 ≤ 1; rw [pt_3]; linarith⟩
  have hv := h1 _ hp
  simp only [KWA3HolderSpace.normalizedField] at hv
  rw [vC2_val k (1/2) hδ0 hδ1, pt_3, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hδ0 _)] at hv
  linarith

/-- C2 contrast: on the same patch the read HOLDS for every `HmuS1` element (floor weight kept). -/
theorem c2_contrast (k : ℕ) {v : MState k} (hv : v ∈ HmuS1 k (1/2)) :
    KWA3HolderSpace.WeightedHolderOn (Q0box k ∩ {q : Point | q 3 ≤ 1}) (1/2) (1/3) (T268 k v) :=
  hmuS1_weightedHolder (fun p hp => ⟨hp.1.2.1, hp.2⟩) (fun p hp => hp.1) hv

/-- (d) witness row: 272's `HmuS_sub` shape (`HmuS ⊆ Hmu`) has NO primed analogue into the two-sided `Hmu`. -/
theorem HmuS1_not_sub_Hmu (k : ℕ) : ¬ HmuS1 k (1/2) ⊆ Hmu k (1/2) := by
  intro hs
  have hv := hs (vC1_in_HmuS1 k (1/2))
  exact vC1_not_HmuS k ⟨(vC1_in_HmuS1 k (1/2)).1, hv⟩

end KWOneSided419C
