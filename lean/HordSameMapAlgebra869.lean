import HordRouteAPostU4a814

/-!
# HordSameMapAlgebra869 — Original `XlamS1`/`KsetS1` Submodule, Fixed-`Gm` `MWClause1` Criterion, and Relative Ambient Extension (`U-GM1a`, v869)

Target: `ORDINARY-HORD-ROUTEA-SAMEGM-SG1A-ALGEBRA-869-Lean` (`hord-samegmalg-869-cc5d86`).
Consumer: input 3 / `hORD`, station `ordjoin` row 9 tier `(b)`: the `MWClause1` carrier/extension
seam of `HordRouteAPostU4a814.HRes0NoUextNoCutReg` and `HordRouteAPostU4a814.U6bTarget`, toward
`ORDINARY-HMUS1-CUT-Lean`.

Proves all five frozen declarations in `SKELETON.lean`:
1. `xlamSubmodule (k : ℕ) (lam : ℝ) : Submodule ℝ (MState k)` with literal carrier `XlamS1 k lam`;
2. `kernelSubmodule (k : ℕ) (lam : ℝ) : Submodule ℝ (MState k) := xlamSubmodule k lam ⊓ LinearMap.ker (PhysLm0 k)`;
3. `kernelSubmodule_coe (k : ℕ) (lam : ℝ) : (kernelSubmodule k lam : Set (MState k)) = KsetS1 k (PhysLm0 k) lam`;
4. `mwClause1_iff_preserve_and_rightInverse`: fixed-`Gm` `KWCut443.MWClause1 k Gm lam` iff `Gm` maps
   `PhysLm0 k (XlamS1 k lam)` into `XlamS1 k lam` and `PhysLm0 k ∘ Gm` is the identity on `PhysLm0 k (XlamS1 k lam)`;
5. `exists_ambient_of_subspace_solver`: relative ambient linear extension via `LinearMap.exists_extend`
   of a supplied compatible subspace solver `GE : E →ₗ[ℝ] MState k`, preserving `MWClause1` and
   agreement on all of `E`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace HordSameMapAlgebra869

open KWMW268 KWOneSided419 KWL0321

theorem Q0box_open (k : ℕ) : IsOpen (Q0box k) :=
  KWMW268Seam.Q0box_open k

theorem Q0box_meas (k : ℕ) : MeasurableSet (Q0box k) :=
  (Q0box_open k).measurableSet

theorem rS1_nonneg_box {k : ℕ} {p : KWTargetPerturbation.Point} (hp : p ∈ Q0box k) :
    0 ≤ rS1 (p 3) :=
  (rS1_pos hp.2.1).le

/-! ## 1. Pointwise Linearity of `KWMW272.lift` -/

theorem lift_add (k : ℕ) (u v : MState k) :
    KWMW272.lift k (u + v) = KWMW272.lift k u + KWMW272.lift k v := by
  funext p
  simp only [KWMW272.lift, Pi.add_apply]
  split_ifs <;> simp

theorem lift_smul (k : ℕ) (c : ℝ) (u : MState k) :
    KWMW272.lift k (c • u) = c • KWMW272.lift k u := by
  funext p
  simp only [KWMW272.lift, Pi.smul_apply]
  split_ifs <;> simp

theorem lift_zero (k : ℕ) :
    KWMW272.lift k (0 : MState k) = 0 := by
  funext p
  simp only [KWMW272.lift, Pi.zero_apply]
  split_ifs <;> rfl

/-! ## 2. Zero and Scalar Closure on `XlamS1` -/

theorem scaledJetW_zero (r : ℝ → ℝ) (p : KWTargetPerturbation.Point) :
    scaledJetW r (0 : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State) p = 0 := by
  unfold scaledJetW
  have hf : fderiv ℝ (0 : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State) p = 0 :=
    congr_fun (fderiv_const (0 : KWA1BackgroundInteraction.State)) p
  rw [hf]
  simp

theorem weightedDensityW_zero (r : ℝ → ℝ) (lam : ℝ) (p : KWTargetPerturbation.Point) :
    weightedDensityW r lam (0 : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State) p = 0 := by
  unfold weightedDensityW
  rw [scaledJetW_zero, mul_zero]

theorem XlamS1_zero (k : ℕ) (lam : ℝ) : (0 : MState k) ∈ XlamS1 k lam := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_zero]
    exact differentiableOn_const 0
  · rw [map_zero]
    exact differentiableOn_const 0
  · rw [map_zero]
    simp [weightedDensityW_zero]

theorem scaledJetW_smul (r : ℝ → ℝ)
    {f : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State}
    {p : KWTargetPerturbation.Point}
    (hf : DifferentiableAt ℝ f p) (c : ℝ) :
    scaledJetW r (c • f) p = c ^ 2 * scaledJetW r f p := by
  have h : fderiv ℝ (c • f) p = c • fderiv ℝ f p := fderiv_const_smul hf c
  unfold scaledJetW
  rw [h]
  simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, smul_comm (r (p 3)) c, Finset.mul_sum, mul_add]

theorem weightedDensityW_smul (r : ℝ → ℝ)
    {f : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State}
    {p : KWTargetPerturbation.Point}
    (hf : DifferentiableAt ℝ f p) (lam c : ℝ) :
    weightedDensityW r lam (c • f) p = c ^ 2 * weightedDensityW r lam f p := by
  unfold weightedDensityW
  rw [scaledJetW_smul r hf]
  ring

theorem XlamS1_smul {k : ℕ} {lam : ℝ} (c : ℝ) {u : MState k} (hu : u ∈ XlamS1 k lam) :
    c • u ∈ XlamS1 k lam := by
  obtain ⟨hs, hd, hi⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_smul]
    exact hs.const_smul c
  · rw [map_smul]
    exact hd.const_smul c
  · rw [map_smul]
    have hcongr : ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensityW rS1 lam (c • T268 k u) p)
        = ∫⁻ p in Q0box k, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (weightedDensityW rS1 lam (T268 k u) p) := by
      refine setLIntegral_congr_fun (Q0box_meas k) (Eventually.of_forall fun p hp => ?_)
      rw [weightedDensityW_smul rS1 ((hd p hp).differentiableAt ((Q0box_open k).mem_nhds hp)),
        ENNReal.ofReal_mul (sq_nonneg c)]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi

/-! ## 3. Weighted-Density Addition Inequality, `AEMeasurable` Witness, and Additive Closure -/

theorem sq_norm_add_le {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem scaledJetW_nonneg (r : ℝ → ℝ)
    (f : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State)
    (p : KWTargetPerturbation.Point) : 0 ≤ scaledJetW r f p := by
  unfold scaledJetW
  positivity

theorem weightedDensityW_rS1_nonneg {k : ℕ} (lam : ℝ)
    (f : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State)
    {p : KWTargetPerturbation.Point} (hp : p ∈ Q0box k) :
    0 ≤ weightedDensityW rS1 lam f p :=
  mul_nonneg (Real.rpow_nonneg (rS1_nonneg_box hp) _) (scaledJetW_nonneg rS1 f p)

theorem scaledJetW_add_le (r : ℝ → ℝ)
    {f g : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State}
    {p : KWTargetPerturbation.Point}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    scaledJetW r (f + g) p ≤ 2 * (scaledJetW r f p + scaledJetW r g p) := by
  have h : fderiv ℝ (f + g) p = fderiv ℝ f p + fderiv ℝ g p := fderiv_add hf hg
  unfold scaledJetW
  rw [h]
  have hs : ∀ axis : Fin 4, ‖r (p 3) • (fderiv ℝ f p + fderiv ℝ g p) (Pi.single axis 1)‖ ^ 2 ≤
      2 * ‖r (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2 +
      2 * ‖r (p 3) • fderiv ℝ g p (Pi.single axis 1)‖ ^ 2 := by
    intro axis
    rw [ContinuousLinearMap.add_apply, smul_add]
    exact sq_norm_add_le _ _
  have hsum := Finset.sum_le_sum (fun axis (_ : axis ∈ Finset.univ) => hs axis)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hv := sq_norm_add_le (f p) (g p)
  simp only [Pi.add_apply] at hv ⊢
  linarith

theorem weightedDensityW_rS1_add_le {k : ℕ}
    {f g : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State}
    {p : KWTargetPerturbation.Point}
    (hp : p ∈ Q0box k) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (lam : ℝ) :
    weightedDensityW rS1 lam (f + g) p ≤
      2 * (weightedDensityW rS1 lam f p + weightedDensityW rS1 lam g p) := by
  unfold weightedDensityW
  have hw := Real.rpow_nonneg (rS1_nonneg_box hp) (-2 * lam - 1)
  have := mul_le_mul_of_nonneg_left (scaledJetW_add_le rS1 hf hg) hw
  linarith

theorem weightedDensityW_rS1_aemeas {k : ℕ} (lam : ℝ)
    {f : KWTargetPerturbation.Point → KWA1BackgroundInteraction.State}
    (hd : DifferentiableOn ℝ f (Q0box k)) :
    AEMeasurable (fun p => ENNReal.ofReal (weightedDensityW rS1 lam f p)) (volume.restrict (Q0box k)) := by
  borelize KWA1BackgroundInteraction.State
  have hr : Measurable (fun p : KWTargetPerturbation.Point => rS1 (p 3)) :=
    (rS1_contDiff (n := 0)).continuous.measurable.comp (measurable_pi_apply 3)
  have hw : Measurable (fun p : KWTargetPerturbation.Point => rS1 (p 3) ^ (-2 * lam - 1)) :=
    hr.pow_const _
  have hv : AEMeasurable (fun p => ‖f p‖ ^ 2) (volume.restrict (Q0box k)) :=
    (hd.continuousOn.norm.pow 2).aemeasurable (Q0box_meas k)
  have hD : ∀ axis : Fin 4,
      Measurable (fun p : KWTargetPerturbation.Point =>
        ‖rS1 (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2) := by
    intro axis
    have h1 : Measurable (fun p : KWTargetPerturbation.Point => fderiv ℝ f p (Pi.single axis 1)) :=
      measurable_fderiv_apply_const ℝ f _
    have h2 : (fun p : KWTargetPerturbation.Point =>
          ‖rS1 (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2) =
        fun p => (‖rS1 (p 3)‖ * ‖fderiv ℝ f p (Pi.single axis 1)‖) ^ 2 := by
      funext p
      rw [norm_smul]
    rw [h2]
    exact (hr.norm.mul h1.norm).pow_const 2
  have hS : AEMeasurable
      (fun p : KWTargetPerturbation.Point =>
        ∑ axis : Fin 4, ‖rS1 (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2)
      (volume.restrict (Q0box k)) :=
    (Finset.measurable_sum Finset.univ (fun axis _ => hD axis)).aemeasurable
  exact (hw.aemeasurable.mul (hv.add hS)).ennreal_ofReal

theorem XlamS1_add {k : ℕ} {lam : ℝ} {u v : MState k}
    (hu : u ∈ XlamS1 k lam) (hv : v ∈ XlamS1 k lam) :
    u + v ∈ XlamS1 k lam := by
  obtain ⟨hs, hd, hi⟩ := hu
  obtain ⟨hs', hd', hi'⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_add]
    exact hs.add hs'
  · rw [map_add]
    exact hd.add hd'
  · rw [map_add]
    have hle : ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensityW rS1 lam (T268 k u + T268 k v) p)
        ≤ ∫⁻ p in Q0box k, ENNReal.ofReal 2 * (ENNReal.ofReal (weightedDensityW rS1 lam (T268 k u) p)
            + ENNReal.ofReal (weightedDensityW rS1 lam (T268 k v) p)) := by
      refine setLIntegral_mono' (Q0box_meas k) fun p hp => ?_
      have hn := (Q0box_open k).mem_nhds hp
      rw [← ENNReal.ofReal_add (weightedDensityW_rS1_nonneg lam _ hp)
            (weightedDensityW_rS1_nonneg lam _ hp),
          ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal
        (weightedDensityW_rS1_add_le hp
          ((hd p hp).differentiableAt hn) ((hd' p hp).differentiableAt hn) lam)
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left' (weightedDensityW_rS1_aemeas lam hd)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hi, hi'⟩)

/-! ## 4. Target Declarations from `SKELETON.lean` -/

noncomputable def xlamSubmodule (k : ℕ) (lam : ℝ) : Submodule ℝ (MState k) where
  carrier := XlamS1 k lam
  zero_mem' := XlamS1_zero k lam
  add_mem' := XlamS1_add
  smul_mem' c _ h := XlamS1_smul c h

noncomputable def kernelSubmodule (k : ℕ) (lam : ℝ) : Submodule ℝ (MState k) :=
  xlamSubmodule k lam ⊓ LinearMap.ker (PhysLm0 k)

theorem kernelSubmodule_coe (k : ℕ) (lam : ℝ) :
    (kernelSubmodule k lam : Set (MState k)) = KsetS1 k (PhysLm0 k) lam := by
  ext u
  simp [kernelSubmodule, KsetS1, xlamSubmodule, LinearMap.mem_ker]

theorem R1m_D268_apply (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k)
    (Gm : MSource k →ₗ[ℝ] MState k) (u : MState k) :
    KWMW248.R1m (D268 k Lm Gm) u = u - Gm (Lm u) := by
  simp [KWMW248.R1m, D268]

theorem mwClause1_iff_preserve_and_rightInverse (k : ℕ) (lam : ℝ)
    (Gm : MSource k →ₗ[ℝ] MState k) :
    KWCut443.MWClause1 k Gm lam ↔
      (∀ u ∈ XlamS1 k lam, Gm (PhysLm0 k u) ∈ XlamS1 k lam) ∧
      (∀ u ∈ XlamS1 k lam, PhysLm0 k (Gm (PhysLm0 k u)) = PhysLm0 k u) := by
  constructor
  · intro hMW
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have hR : KWMW248.R1m (D268 k (PhysLm0 k) Gm) u ∈ KsetS1 k (PhysLm0 k) lam := hMW u hu
      have hsub : u - Gm (PhysLm0 k u) ∈ XlamS1 k lam := by
        simpa [R1m_D268_apply] using hR.1
      have hdiff : u - (u - Gm (PhysLm0 k u)) ∈ XlamS1 k lam :=
        (xlamSubmodule k lam).sub_mem hu hsub
      simpa [sub_sub_cancel] using hdiff
    · have hR : KWMW248.R1m (D268 k (PhysLm0 k) Gm) u ∈ KsetS1 k (PhysLm0 k) lam := hMW u hu
      have hker : PhysLm0 k (u - Gm (PhysLm0 k u)) = 0 := by
        simpa [R1m_D268_apply] using hR.2
      rw [map_sub] at hker
      exact (sub_eq_zero.mp hker).symm
  · rintro ⟨hpres, hright⟩ u hu
    rw [R1m_D268_apply]
    refine ⟨(xlamSubmodule k lam).sub_mem hu (hpres u hu), ?_⟩
    rw [map_sub, hright u hu, sub_self]

theorem exists_ambient_of_subspace_solver (k : ℕ) (lam : ℝ)
    (E : Submodule ℝ (MSource k))
    (hE : ∀ u ∈ XlamS1 k lam, PhysLm0 k u ∈ E)
    (GE : E →ₗ[ℝ] MState k)
    (hpres : ∀ u (hu : u ∈ XlamS1 k lam), GE ⟨PhysLm0 k u, hE u hu⟩ ∈ XlamS1 k lam)
    (hright : ∀ u (hu : u ∈ XlamS1 k lam), PhysLm0 k (GE ⟨PhysLm0 k u, hE u hu⟩) = PhysLm0 k u) :
    ∃ Gm : MSource k →ₗ[ℝ] MState k,
      KWCut443.MWClause1 k Gm lam ∧ ∀ s : E, Gm s = GE s := by
  obtain ⟨Gm, hGm⟩ := LinearMap.exists_extend GE
  have hGm_eq : ∀ s : E, Gm s = GE s := fun s =>
    congrArg (fun F : E →ₗ[ℝ] MState k => F s) hGm
  refine ⟨Gm, (mwClause1_iff_preserve_and_rightInverse k lam Gm).mpr ⟨?_, ?_⟩, hGm_eq⟩
  · intro u hu
    rw [show Gm (PhysLm0 k u) = Gm (⟨PhysLm0 k u, hE u hu⟩ : E) from rfl, hGm_eq]
    exact hpres u hu
  · intro u hu
    rw [show Gm (PhysLm0 k u) = Gm (⟨PhysLm0 k u, hE u hu⟩ : E) from rfl, hGm_eq]
    exact hright u hu

end HordSameMapAlgebra869
