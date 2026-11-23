import HordR444CoordinateOperator785
import HordU4aSeamNull804
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical Topology ContDiff Matrix
namespace HordU4aAllSlabKernelIdentity807
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWCut443
open HordR444CoordinateOperator785

/-! Lean port of the accepted written proof 793 PROOF.md section 3 (S2-S4; S1 is imported from
HordU4aSeamNull804, the off-seam identity from HordR444CoordinateOperator785). -/

/-- Divergence part `D` of `Lcoord785 M444 B1444` (793 PROOF.md section 3). -/
noncomputable def divPart (Ψ : KWTargetPerturbation.Point → HordR444CoordinateOperator785.State)
    (x : KWTargetPerturbation.Point) : HordR444CoordinateOperator785.State :=
  ∑ j : Fin 4, M444 j (fderiv ℝ Ψ x (Pi.single j 1))

/-- Minus the zeroth-order part, `G` (793 PROOF.md section 3). -/
noncomputable def zeroPart (Ψ : KWTargetPerturbation.Point → HordR444CoordinateOperator785.State)
    (x : KWTargetPerturbation.Point) : HordR444CoordinateOperator785.State :=
  -((x 3)⁻¹ • B1444 (Ψ x))

/-- (★) `Lcoord785 M444 B1444 Ψ x = D x - G x` for every `x`. -/
theorem lcoord785_eq_sub (Ψ : KWTargetPerturbation.Point → HordR444CoordinateOperator785.State)
    (x : KWTargetPerturbation.Point) :
    Lcoord785 M444 B1444 Ψ x = divPart Ψ x - zeroPart Ψ x := by
  simp only [Lcoord785, divPart, zeroPart, sub_neg_eq_add]

/-- S1 + S2': almost every point of `Slab` satisfies `D = G`. -/
theorem ae_divPart_eq_zeroPart (k : ℕ) (lam : ℝ) (u : MState k)
    (hu : u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam) :
    ∀ᵐ x ∂(volume : Measure KWTargetPerturbation.Point),
      x ∈ Slab → divPart (lift k u) x = zeroPart (lift k u) x := by
  filter_upwards [measure_zero_iff_ae_nmem.1 (HordU4aSeamNull804.seamSet_null k)] with x hN hx
  have hx3 : x 3 ∈ Icc (0 : ℝ) 4 := ⟨hx.1.le, hx.2.le⟩
  have h0 := lcoord444_lift_eq_zero_off_seam k lam u hu x hx hx3
    (HordU4aSeamNull804.chart_proj_mem_Q0box_of_not_mem_seamSet k x hx hx3 hN)
  rw [lcoord785_eq_sub] at h0
  exact sub_eq_zero.1 h0

/-- (Q1) points of the cube `Icc (p - h) (p + h)` lie within sup-distance `h` of `p`. -/
theorem norm_sub_le_of_mem_cube {p x : KWTargetPerturbation.Point} {h : ℝ} (hh : 0 ≤ h)
    (hx : x ∈ Icc (fun i => p i - h) (fun i => p i + h)) : ‖x - p‖ ≤ h := by
  refine (pi_norm_le_iff_of_nonneg hh).2 fun i => ?_
  have h1 : p i - h ≤ x i := hx.1 i
  have h2 : x i ≤ p i + h := hx.2 i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  constructor <;> linarith

/-- (Q2) the cube lies in `Slab` when `h < p 3` and `h < 4 - p 3`. -/
theorem cube_subset_slab {p : KWTargetPerturbation.Point} {h : ℝ} (hh3 : h < p 3)
    (hh4 : h < 4 - p 3) : Icc (fun i => p i - h) (fun i => p i + h) ⊆ Slab := by
  intro x hx
  have h1 : p 3 - h ≤ x 3 := hx.1 3
  have h2 : x 3 ≤ p 3 + h := hx.2 3
  exact ⟨by linarith, by linarith⟩

/-- (Q3) volume of a box all of whose sides have length `d`. -/
theorem volume_real_Icc_of_sub {ι : Type*} [Fintype ι] {a b : ι → ℝ} {d : ℝ}
    (hd : ∀ i, b i - a i = d) (hd0 : 0 ≤ d) :
    (volume : Measure (ι → ℝ)).real (Icc a b) = d ^ Fintype.card ι := by
  have hab : a ≤ b := fun i => by linarith [hd i]
  rw [measureReal_def, Real.volume_Icc_pi_toReal hab, Finset.prod_congr rfl (fun i _ => hd i),
    Finset.prod_const, Finset.card_univ]

/-- S4: the box divergence theorem on a closed box `Icc lo hi ⊆ Slab` with the interior and face
estimates, centred at `p` (793 PROOF.md section 3, S4, with the linear part of `Ψ` at `p` subtracted). -/
theorem box_estimate (Ψ : KWTargetPerturbation.Point → HordR444CoordinateOperator785.State)
    (hΨ : DifferentiableOn ℝ Ψ Slab)
    (hae : ∀ᵐ x ∂(volume : Measure KWTargetPerturbation.Point),
      x ∈ Slab → divPart Ψ x = zeroPart Ψ x)
    (p lo hi : KWTargetPerturbation.Point) (hle : lo ≤ hi) (hQ : Icc lo hi ⊆ Slab)
    (ε h W : ℝ) (hε : 0 ≤ ε)
    (hR : ∀ x ∈ Icc lo hi, ‖Ψ x - Ψ p - fderiv ℝ Ψ p (x - p)‖ ≤ ε * h)
    (hG : ∀ x ∈ Icc lo hi, ‖zeroPart Ψ x - zeroPart Ψ p‖ ≤ ε)
    (hW : ∀ j : Fin 4, (volume : Measure (Fin 3 → ℝ)).real
      (Icc (lo ∘ Fin.succAbove j) (hi ∘ Fin.succAbove j)) = W)
    (hV : (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) = 2 * h * W) :
    (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) *
        ‖zeroPart Ψ p - divPart Ψ p‖ ≤
      (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) *
        (ε * (1 + ∑ j : Fin 4, ‖M444 j‖)) := by
  have hΨd : ∀ x ∈ Slab, HasFDerivAt Ψ (fderiv ℝ Ψ x) x := fun x hx =>
    ((hΨ x hx).differentiableAt (Slab_open.mem_nhds hx)).hasFDerivAt
  have hΨc : ContinuousOn Ψ Slab := hΨ.continuousOn
  have hGc : ContinuousOn (zeroPart Ψ) Slab := by
    have h3 : ContinuousOn (fun x : KWTargetPerturbation.Point => (x 3)⁻¹) Slab :=
      (continuous_apply 3).continuousOn.inv₀ fun x hx => ne_of_gt hx.1
    exact (h3.smul (B1444.continuous.comp_continuousOn hΨc)).neg
  set A := fderiv ℝ Ψ p with hA_def
  let R : KWTargetPerturbation.Point → HordR444CoordinateOperator785.State :=
    fun x => Ψ x - A x - (Ψ p - A p)
  have hRx : ∀ x, R x = Ψ x - Ψ p - A (x - p) := fun x => by
    simp only [R, map_sub]; abel
  let f : Fin (3 + 1) → KWTargetPerturbation.Point → HordR444CoordinateOperator785.State :=
    fun j x => M444 j (R x)
  let f' : Fin (3 + 1) → KWTargetPerturbation.Point →
      (KWTargetPerturbation.Point →L[ℝ] HordR444CoordinateOperator785.State) :=
    fun j x => (M444 j).comp (fderiv ℝ Ψ x - A)
  have hI : ∀ x, (∑ i, f' i x (Pi.single i 1)) = divPart Ψ x - divPart Ψ p := by
    intro x
    simp only [f', divPart, hA_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      map_sub, Finset.sum_sub_distrib]
  have hRc : ContinuousOn R (Icc lo hi) :=
    ((hΨc.mono hQ).sub A.continuous.continuousOn).sub continuousOn_const
  have Hc : ∀ i, ContinuousOn (f i) (Icc lo hi) := fun i =>
    (M444 i).continuous.comp_continuousOn hRc
  have Hd : ∀ x ∈ (Set.pi Set.univ fun i => Ioo (lo i) (hi i)) \ (∅ : Set KWTargetPerturbation.Point),
      ∀ i, HasFDerivAt (f i) (f' i x) x := by
    intro x hx i
    have hxQ : x ∈ Icc lo hi :=
      ⟨fun j => (mem_univ_pi.1 hx.1 j).1.le, fun j => (mem_univ_pi.1 hx.1 j).2.le⟩
    have hRd : HasFDerivAt R (fderiv ℝ Ψ x - A) x :=
      ((hΨd x (hQ hxQ)).sub A.hasFDerivAt).sub_const (Ψ p - A p)
    exact (M444 i).hasFDerivAt.comp x hRd
  have hDG : ∀ᵐ x ∂(volume.restrict (Icc lo hi)), divPart Ψ x = zeroPart Ψ x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae] with x hxQ hx
    exact hx (hQ hxQ)
  have hIae : (fun x => zeroPart Ψ x - divPart Ψ p) =ᵐ[volume.restrict (Icc lo hi)]
      (fun x => ∑ i, f' i x (Pi.single i 1)) := by
    filter_upwards [hDG] with x hx
    rw [hI x, hx]
  have hint : IntegrableOn (fun x => zeroPart Ψ x - divPart Ψ p) (Icc lo hi) :=
    ContinuousOn.integrableOn_compact isCompact_Icc ((hGc.mono hQ).sub continuousOn_const)
  have Hi : IntegrableOn (fun x => ∑ i, f' i x (Pi.single i 1)) (Icc lo hi) :=
    hint.congr_fun_ae hIae
  have hDT := integral_divergence_of_hasFDerivWithinAt_off_countable' lo hi hle f f' ∅
    countable_empty Hc Hd Hi
  -- face estimate
  have hface : ∀ (i : Fin (3 + 1)) (c : ℝ), c ∈ Icc (lo i) (hi i) →
      ‖∫ y in Icc (lo ∘ Fin.succAbove i) (hi ∘ Fin.succAbove i), f i (Fin.insertNth i c y)‖ ≤
        ‖M444 i‖ * (ε * h) * W := by
    intro i c hc
    rw [← hW i]
    refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun y hy => ?_
    have hxQ : Fin.insertNth i c y ∈ Icc lo hi := Fin.insertNth_mem_Icc.2 ⟨hc, hy⟩
    calc ‖f i (Fin.insertNth i c y)‖ = ‖M444 i (R (Fin.insertNth i c y))‖ := rfl
      _ ≤ ‖M444 i‖ * ‖R (Fin.insertNth i c y)‖ := (M444 i).le_opNorm _
      _ ≤ ‖M444 i‖ * (ε * h) := by
          gcongr
          rw [hRx]
          exact hR _ hxQ
  have hnorm : ‖∫ x in Icc lo hi, ∑ i, f' i x (Pi.single i 1)‖ ≤
      ∑ i : Fin (3 + 1), 2 * (‖M444 i‖ * (ε * h) * W) := by
    refine (congrArg norm hDT).le.trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sub_le _ _).trans ?_
    have h1 := hface i (hi i) ⟨hle i, le_rfl⟩
    have h2 := hface i (lo i) ⟨le_rfl, hle i⟩
    linarith
  have hsum : ∑ i : Fin (3 + 1), 2 * (‖M444 i‖ * (ε * h) * W) =
      (2 * h * W) * ε * ∑ j : Fin 4, ‖M444 j‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- interior estimate
  have hint2 : IntegrableOn (fun _ : KWTargetPerturbation.Point => zeroPart Ψ p - divPart Ψ p)
      (Icc lo hi) := integrableOn_const.2 (Or.inr isCompact_Icc.measure_lt_top)
  have hInt : ∫ x in Icc lo hi, ((zeroPart Ψ x - divPart Ψ p) - (zeroPart Ψ p - divPart Ψ p)) =
      (∫ x in Icc lo hi, (zeroPart Ψ x - divPart Ψ p)) -
        (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) •
          (zeroPart Ψ p - divPart Ψ p) := by
    rw [integral_sub hint hint2, setIntegral_const]
  have hLHS : ‖(∫ x in Icc lo hi, (zeroPart Ψ x - divPart Ψ p)) -
      (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) •
        (zeroPart Ψ p - divPart Ψ p)‖ ≤
      ε * (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) := by
    rw [← hInt]
    refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun x hx => ?_
    rw [sub_sub_sub_cancel_right]
    exact hG x hx
  have hEq : ∫ x in Icc lo hi, (zeroPart Ψ x - divPart Ψ p) =
      ∫ x in Icc lo hi, ∑ i, f' i x (Pi.single i 1) := integral_congr_ae hIae
  have hV0 : 0 ≤ (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) :=
    measureReal_nonneg
  have key : ‖(volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) •
      (zeroPart Ψ p - divPart Ψ p)‖ ≤
      ε * (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) +
        (2 * h * W) * ε * ∑ j : Fin 4, ‖M444 j‖ := by
    calc _ = ‖(∫ x in Icc lo hi, (zeroPart Ψ x - divPart Ψ p)) -
          ((∫ x in Icc lo hi, (zeroPart Ψ x - divPart Ψ p)) -
            (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) •
              (zeroPart Ψ p - divPart Ψ p))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖∫ x in Icc lo hi, (zeroPart Ψ x - divPart Ψ p)‖ +
          ‖(∫ x in Icc lo hi, (zeroPart Ψ x - divPart Ψ p)) -
            (volume : Measure KWTargetPerturbation.Point).real (Icc lo hi) •
              (zeroPart Ψ p - divPart Ψ p)‖ := norm_sub_le _ _
      _ ≤ _ := by
          rw [hEq] at hLHS ⊢
          linarith [hnorm, hsum]
  rw [norm_smul, Real.norm_of_nonneg hV0, ← hV] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-- S3 + S4 + conclusion: at every `p ∈ Slab`, `D p = G p`. -/
theorem divPart_eq_zeroPart_of_ae
    (Ψ : KWTargetPerturbation.Point → HordR444CoordinateOperator785.State)
    (hΨ : DifferentiableOn ℝ Ψ Slab)
    (hae : ∀ᵐ x ∂(volume : Measure KWTargetPerturbation.Point),
      x ∈ Slab → divPart Ψ x = zeroPart Ψ x)
    (p : KWTargetPerturbation.Point) (hp : p ∈ Slab) : divPart Ψ p = zeroPart Ψ p := by
  have hΨd : ∀ x ∈ Slab, HasFDerivAt Ψ (fderiv ℝ Ψ x) x := fun x hx =>
    ((hΨ x hx).differentiableAt (Slab_open.mem_nhds hx)).hasFDerivAt
  have hGc : ContinuousOn (zeroPart Ψ) Slab := by
    have h3 : ContinuousOn (fun x : KWTargetPerturbation.Point => (x 3)⁻¹) Slab :=
      (continuous_apply 3).continuousOn.inv₀ fun x hx => ne_of_gt hx.1
    exact (h3.smul (B1444.continuous.comp_continuousOn hΨ.continuousOn)).neg
  set C : ℝ := ∑ j : Fin 4, ‖M444 j‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => norm_nonneg _
  refine (eq_of_forall_dist_le fun ε0 hε0 => ?_).symm
  rw [dist_eq_norm]
  set ε : ℝ := ε0 / (1 + C) with hε_def
  have hε : 0 < ε := div_pos hε0 (by linarith)
  have hεC : ε * (1 + C) = ε0 := div_mul_cancel₀ ε0 (by linarith)
  -- S3: differentiability at `p` and continuity of `G` at `p`
  obtain ⟨δ₁, hδ₁, hRδ⟩ := Metric.eventually_nhds_iff.1
    ((HasFDerivAtFilter.isLittleO (hΨd p hp)).def hε)
  obtain ⟨δ₂, hδ₂, hGδ⟩ :=
    Metric.continuousAt_iff.1 (hGc.continuousAt (Slab_open.mem_nhds hp)) ε hε
  obtain ⟨h, hh0, hh1, hh2, hh3, hh4⟩ :
      ∃ h : ℝ, 0 < h ∧ h < δ₁ ∧ h < δ₂ ∧ h < p 3 ∧ h < 4 - p 3 := by
    have hp3 : 0 < p 3 := hp.1
    have hp4 : 0 < 4 - p 3 := by linarith [hp.2]
    have m1 := min_le_left (min δ₁ δ₂) (min (p 3) (4 - p 3))
    have m2 := min_le_right (min δ₁ δ₂) (min (p 3) (4 - p 3))
    have m3 := min_le_left δ₁ δ₂
    have m4 := min_le_right δ₁ δ₂
    have m5 := min_le_left (p 3) (4 - p 3)
    have m6 := min_le_right (p 3) (4 - p 3)
    have hm : 0 < min (min δ₁ δ₂) (min (p 3) (4 - p 3)) :=
      lt_min (lt_min hδ₁ hδ₂) (lt_min hp3 hp4)
    exact ⟨min (min δ₁ δ₂) (min (p 3) (4 - p 3)) / 2, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  have hle : (fun i => p i - h) ≤ (fun i => p i + h) := fun i => by
    show p i - h ≤ p i + h
    linarith
  have hQ := cube_subset_slab (p := p) hh3 hh4
  have hR : ∀ x ∈ Icc (fun i => p i - h) (fun i => p i + h),
      ‖Ψ x - Ψ p - fderiv ℝ Ψ p (x - p)‖ ≤ ε * h := by
    intro x hx
    have hxp := norm_sub_le_of_mem_cube hh0.le hx
    have hd : dist x p < δ₁ := by rw [dist_eq_norm]; linarith
    calc _ ≤ ε * ‖x - p‖ := hRδ hd
      _ ≤ ε * h := by gcongr
  have hG : ∀ x ∈ Icc (fun i => p i - h) (fun i => p i + h),
      ‖zeroPart Ψ x - zeroPart Ψ p‖ ≤ ε := by
    intro x hx
    have hxp := norm_sub_le_of_mem_cube hh0.le hx
    have hd : dist x p < δ₂ := by rw [dist_eq_norm]; linarith
    have := hGδ hd
    rw [dist_eq_norm] at this
    exact this.le
  have hW : ∀ j : Fin 4, (volume : Measure (Fin 3 → ℝ)).real
      (Icc ((fun i => p i - h) ∘ Fin.succAbove j) ((fun i => p i + h) ∘ Fin.succAbove j)) =
        (2 * h) ^ 3 := by
    intro j
    rw [volume_real_Icc_of_sub (d := 2 * h) (fun i => by simp only [Function.comp]; ring)
      (by linarith), Fintype.card_fin]
  have hV : (volume : Measure KWTargetPerturbation.Point).real
      (Icc (fun i => p i - h) (fun i => p i + h)) = 2 * h * (2 * h) ^ 3 := by
    rw [volume_real_Icc_of_sub (ι := Fin 4) (d := 2 * h) (fun i => by ring) (by linarith),
      Fintype.card_fin]
    ring
  have hB := box_estimate Ψ hΨ hae p _ _ hle hQ ε h _ hε.le hR hG hW hV
  have hVpos : 0 < (volume : Measure KWTargetPerturbation.Point).real
      (Icc (fun i => p i - h) (fun i => p i + h)) := by
    rw [hV]; positivity
  have := le_of_mul_le_mul_left hB hVpos
  rw [← hC, hεC] at this
  exact this

/-- The literal all-Slab U4a kernel identity (e): the 785 card header (eaafbf510b4318d16120/kw-three-track-program-785/cards/HordR444CoordinateOperator785/SKELETON.lean:38-40), unchanged. -/
theorem lcoord444_lift_eq_zero (k : ℕ) (lam : ℝ) :
    ∀ u ∈ KsetS1 k (KWL0321.PhysLm0 k) lam, ∀ p ∈ Slab, Lcoord785 M444 B1444 (lift k u) p = 0 := by
  intro u hu p hp
  rw [lcoord785_eq_sub, sub_eq_zero]
  exact divPart_eq_zeroPart_of_ae (lift k u) hu.1.1 (ae_divPart_eq_zeroPart k lam u hu) p hp

end HordU4aAllSlabKernelIdentity807
