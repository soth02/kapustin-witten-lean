import Seam272
import Nonvac272
/-! Job 343: `XlamS k lam` (Seam272.lean:25) is an `ℝ`-submodule of `MState k` (NEW-XLAMS-SUBMOD, 320 dag),
and the S8 reduction `exists_MWHypS_iff` (320 PROOF.md:80). Import only; no accepted module is edited. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace KWMW343
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

/-- The chart cube is open (needed to pass from `DifferentiableOn` to `DifferentiableAt`). -/
theorem Q0box_open (k : ℕ) : IsOpen (Q0box k) := by
  have : Q0box k = (⋂ j : Fin 3, ({p : Point | -a k < p (Fin.castSucc j)} ∩ {p | p (Fin.castSucc j) < a k}))
      ∩ ({p : Point | 0 < p 3} ∩ {p | p 3 < 4}) := by
    ext p; simp [Q0box]
  rw [this]
  refine IsOpen.inter (isOpen_iInter_of_finite fun j => ?_) ?_
  · exact (isOpen_lt continuous_const (continuous_apply _)).inter (isOpen_lt (continuous_apply _) continuous_const)
  · exact (isOpen_lt continuous_const (continuous_apply 3)).inter (isOpen_lt (continuous_apply 3) continuous_const)

theorem Q0box_meas (k : ℕ) : MeasurableSet (Q0box k) := (Q0box_open k).measurableSet

theorem rS_nonneg_box {k : ℕ} {p : Point} (hp : p ∈ Q0box k) : 0 ≤ rS (p 3) := (rS_pos hp.2.1 hp.2.2).le

/-! ## The lift is linear. -/

theorem lift_add (k : ℕ) (u v : MState k) : lift k (u + v) = lift k u + lift k v := by
  funext p; simp only [lift, Pi.add_apply]; split_ifs <;> simp

theorem lift_smul (k : ℕ) (c : ℝ) (u : MState k) : lift k (c • u) = c • lift k u := by
  funext p; simp only [lift, Pi.smul_apply]; split_ifs <;> simp

theorem lift_zero (k : ℕ) : lift k (0 : MState k) = 0 := by
  funext p; simp only [lift, Pi.zero_apply]; split_ifs <;> rfl

/-! ## Exponent receipt (L-2072984b0087): the weighted density is 2-homogeneous. -/

theorem scaledJet_smul {f : Point → KWA1BackgroundInteraction.State} {p : Point}
    (hf : DifferentiableAt ℝ f p) (c : ℝ) : scaledJet (c • f) p = c ^ 2 * scaledJet f p := by
  have h : fderiv ℝ (c • f) p = c • fderiv ℝ f p := fderiv_const_smul hf c
  unfold scaledJet
  rw [h]
  simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_comm (rS (p 3)) c, Finset.mul_sum, mul_add]

theorem weightedDensity_smul {f : Point → KWA1BackgroundInteraction.State} {p : Point}
    (hf : DifferentiableAt ℝ f p) (lam c : ℝ) :
    weightedDensity lam (c • f) p = c ^ 2 * weightedDensity lam f p := by
  unfold weightedDensity; rw [scaledJet_smul hf]; ring

/-! ## (a) smul clause (first test). -/

theorem XlamS_smul {k : ℕ} {lam : ℝ} (c : ℝ) {u : MState k} (hu : u ∈ XlamS k lam) : c • u ∈ XlamS k lam := by
  obtain ⟨hs, hd, hi⟩ := hu
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_smul]; exact hs.const_smul c
  · rw [map_smul]; exact hd.const_smul c
  · rw [map_smul]
    have hcongr : ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (c • T268 k u) p)
        = ∫⁻ p in Q0box k, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (weightedDensity lam (T268 k u) p) := by
      refine setLIntegral_congr_fun (Q0box_meas k) (Eventually.of_forall fun p hp => ?_)
      rw [weightedDensity_smul ((hd p hp).differentiableAt ((Q0box_open k).mem_nhds hp)),
        ENNReal.ofReal_mul (sq_nonneg c)]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi

/-! ## (a) add clause. -/

theorem sq_norm_add_le {E : Type*} [NormedAddCommGroup E] (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem scaledJet_nonneg (f : Point → KWA1BackgroundInteraction.State) (p : Point) : 0 ≤ scaledJet f p := by
  unfold scaledJet; positivity

theorem weightedDensity_nonneg {k : ℕ} (lam : ℝ) (f : Point → KWA1BackgroundInteraction.State) {p : Point}
    (hp : p ∈ Q0box k) : 0 ≤ weightedDensity lam f p :=
  mul_nonneg (Real.rpow_nonneg (rS_nonneg_box hp) _) (scaledJet_nonneg f p)

theorem scaledJet_add_le {f g : Point → KWA1BackgroundInteraction.State} {p : Point}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    scaledJet (f + g) p ≤ 2 * (scaledJet f p + scaledJet g p) := by
  have h : fderiv ℝ (f + g) p = fderiv ℝ f p + fderiv ℝ g p := fderiv_add hf hg
  unfold scaledJet
  rw [h]
  have hs : ∀ axis : Fin 4, ‖rS (p 3) • (fderiv ℝ f p + fderiv ℝ g p) (Pi.single axis 1)‖ ^ 2 ≤
      2 * ‖rS (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2 + 2 * ‖rS (p 3) • fderiv ℝ g p (Pi.single axis 1)‖ ^ 2 := by
    intro axis
    rw [ContinuousLinearMap.add_apply, smul_add]
    exact sq_norm_add_le _ _
  have hsum := Finset.sum_le_sum (fun axis (_ : axis ∈ Finset.univ) => hs axis)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hv := sq_norm_add_le (f p) (g p)
  simp only [Pi.add_apply] at hv ⊢
  linarith

theorem weightedDensity_add_le {k : ℕ} {f g : Point → KWA1BackgroundInteraction.State} {p : Point}
    (hp : p ∈ Q0box k) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (lam : ℝ) :
    weightedDensity lam (f + g) p ≤ 2 * (weightedDensity lam f p + weightedDensity lam g p) := by
  unfold weightedDensity
  have hw := Real.rpow_nonneg (rS_nonneg_box hp) (-2 * lam - 1)
  have := mul_le_mul_of_nonneg_left (scaledJet_add_le hf hg) hw
  linarith

/-- Measurability (the one analytic input of the `+` clause: `∫⁻` is superadditive, not subadditive,
on non-measurable integrands). -/
theorem weightedDensity_aemeas {k : ℕ} (lam : ℝ) {f : Point → KWA1BackgroundInteraction.State}
    (hd : DifferentiableOn ℝ f (Q0box k)) :
    AEMeasurable (fun p => ENNReal.ofReal (weightedDensity lam f p)) (volume.restrict (Q0box k)) := by
  borelize KWA1BackgroundInteraction.State
  have hr : Measurable (fun p : Point => rS (p 3)) :=
    (rS_contDiff (n := 0)).continuous.measurable.comp (measurable_pi_apply 3)
  have hw : Measurable (fun p : Point => rS (p 3) ^ (-2 * lam - 1)) := hr.pow_const _
  have hv : AEMeasurable (fun p => ‖f p‖ ^ 2) (volume.restrict (Q0box k)) :=
    (hd.continuousOn.norm.pow 2).aemeasurable (Q0box_meas k)
  have hD : ∀ axis : Fin 4, Measurable (fun p : Point => ‖rS (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2) := by
    intro axis
    have h1 : Measurable (fun p : Point => fderiv ℝ f p (Pi.single axis 1)) := measurable_fderiv_apply_const ℝ f _
    have h2 : (fun p : Point => ‖rS (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2) =
        fun p => (‖rS (p 3)‖ * ‖fderiv ℝ f p (Pi.single axis 1)‖) ^ 2 := by
      funext p; rw [norm_smul]
    rw [h2]
    exact (hr.norm.mul h1.norm).pow_const 2
  have hS : AEMeasurable (fun p : Point => ∑ axis : Fin 4, ‖rS (p 3) • fderiv ℝ f p (Pi.single axis 1)‖ ^ 2)
      (volume.restrict (Q0box k)) :=
    (Finset.measurable_sum Finset.univ (fun axis _ => hD axis)).aemeasurable
  exact (hw.aemeasurable.mul (hv.add hS)).ennreal_ofReal

theorem XlamS_add {k : ℕ} {lam : ℝ} {u v : MState k} (hu : u ∈ XlamS k lam) (hv : v ∈ XlamS k lam) :
    u + v ∈ XlamS k lam := by
  obtain ⟨hs, hd, hi⟩ := hu
  obtain ⟨hs', hd', hi'⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_add]; exact hs.add hs'
  · rw [map_add]; exact hd.add hd'
  · rw [map_add]
    have hle : ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k u + T268 k v) p)
        ≤ ∫⁻ p in Q0box k, ENNReal.ofReal 2 * (ENNReal.ofReal (weightedDensity lam (T268 k u) p)
            + ENNReal.ofReal (weightedDensity lam (T268 k v) p)) := by
      refine setLIntegral_mono' (Q0box_meas k) fun p hp => ?_
      have hn := (Q0box_open k).mem_nhds hp
      rw [← ENNReal.ofReal_add (weightedDensity_nonneg lam _ hp) (weightedDensity_nonneg lam _ hp),
        ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal
        (weightedDensity_add_le hp ((hd p hp).differentiableAt hn) ((hd' p hp).differentiableAt hn) lam)
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (weightedDensity_aemeas lam hd)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hi, hi'⟩)

theorem XlamS_zero (k : ℕ) (lam : ℝ) : (0 : MState k) ∈ XlamS k lam := by
  obtain ⟨w, hw, _⟩ := KWMW272X.XlamS_nonzero k lam
  simpa using XlamS_smul 0 hw

/-- (a) NEW-XLAMS-SUBMOD: the Submodule term with carrier `XlamS k lam`. -/
noncomputable def XlamSSub (k : ℕ) (lam : ℝ) : Submodule ℝ (MState k) where
  carrier := XlamS k lam
  add_mem' := XlamS_add
  zero_mem' := XlamS_zero k lam
  smul_mem' c _ h := XlamS_smul c h

theorem XlamSSub_carrier (k : ℕ) (lam : ℝ) : ((XlamSSub k lam : Submodule ℝ (MState k)) : Set (MState k)) = XlamS k lam := rfl

/-- NEW-KSETS-SUBMOD: `KsetS = XlamS ⊓ ker Lm`. -/
noncomputable def KsetSSub (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : Submodule ℝ (MState k) :=
  XlamSSub k lam ⊓ LinearMap.ker Lm

theorem KsetSSub_carrier (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) :
    ((KsetSSub k Lm lam : Submodule ℝ (MState k)) : Set (MState k)) = KsetS k Lm lam := by
  ext u; simp [KsetSSub, KsetS, XlamSSub, LinearMap.mem_ker]

/-- 320 dag name (NEW-XLAMS-SUBMOD, dag.json:52): `XlamS` is the carrier of a submodule. -/
theorem XlamS_submodule (k : ℕ) (lam : ℝ) : ∃ S : Submodule ℝ (MState k), (S : Set (MState k)) = XlamS k lam :=
  ⟨XlamSSub k lam, XlamSSub_carrier k lam⟩

/-- 320 dag name (NEW-KSETS-SUBMOD, dag.json:53). -/
theorem KsetS_submodule (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) :
    ∃ S : Submodule ℝ (MState k), (S : Set (MState k)) = KsetS k Lm lam :=
  ⟨KsetSSub k Lm lam, KsetSSub_carrier k Lm lam⟩

/-! ## (b) S8: `exists_MWHypS_iff` (320 PROOF.md:80, literally: for every linear Lm,
(∃ Gm, MWHypS k Lm Gm λ) ⇔ (∀μ, λ<μ<1 → KsetS k Lm λ ⊆ HmuS k μ)). -/

theorem R1m_D268 (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (Gm : MSource k →ₗ[ℝ] MState k) (x : MState k) :
    KWMW248.R1m (D268 k Lm Gm) x = x - Gm (Lm x) := by
  simp [KWMW248.R1m, D268]

/-- Conjunct (A) of `MWHypS` is witnessed by some `Gm` for every linear `Lm` (no analytic content). -/
theorem exists_Gm_R1m (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) :
    ∃ Gm : MSource k →ₗ[ℝ] MState k, ∀ x ∈ XlamS k lam, KWMW248.R1m (D268 k Lm Gm) x ∈ KsetS k Lm lam := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (KsetSSub k Lm lam)
  let C' : Submodule ℝ (MState k) := C ⊓ XlamSSub k lam
  let f : C' →ₗ[ℝ] MSource k := Lm.comp C'.subtype
  have hf : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c hc => ?_
    have hc1 : (c : MState k) ∈ C := c.2.1
    have hc2 : (c : MState k) ∈ XlamS k lam := c.2.2
    have hL : Lm (c : MState k) = 0 := hc
    have hK : (c : MState k) ∈ KsetSSub k Lm lam := ⟨hc2, hL⟩
    exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ hK hc1)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨C'.subtype.comp g, fun x hx => ?_⟩
  have htop : x ∈ KsetSSub k Lm lam ⊔ C := by rw [hC.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 htop
  have hyX : y ∈ XlamS k lam := hy.1
  have hLy : Lm y = 0 := hy.2
  have hzX : z ∈ XlamS k lam := by
    have : z = x - y := by rw [← hyz]; abel
    rw [this]; exact XlamS_add hx (by simpa using XlamS_smul (-1) hyX)
  have hz' : z ∈ C' := ⟨hz, hzX⟩
  have hgz : g (Lm z) = ⟨z, hz'⟩ := by
    have := LinearMap.congr_fun hg ⟨z, hz'⟩
    simpa [f] using this
  have hLx : Lm x = Lm z := by rw [← hyz, map_add, hLy, zero_add]
  rw [R1m_D268, LinearMap.comp_apply, hLx, hgz]
  have : x - z = y := by rw [← hyz]; abel
  simp only [Submodule.coe_subtype]
  rw [this]
  exact ⟨hyX, hLy⟩

theorem exists_MWHypS_iff (k : ℕ) (lam : ℝ) (Lm : MState k →ₗ[ℝ] MSource k) :
    (∃ Gm : MSource k →ₗ[ℝ] MState k, MWHypS k Lm Gm lam) ↔
      ∀ mu : ℝ, lam < mu → mu < 1 → KsetS k Lm lam ⊆ HmuS k mu := by
  constructor
  · rintro ⟨Gm, h⟩; exact h.2
  · intro hB
    obtain ⟨Gm, hA⟩ := exists_Gm_R1m k Lm lam
    exact ⟨Gm, hA, hB⟩

/-! ## (c) control: a FIXED `Gm` does not inherit this. At `Gm = 0`, conjunct (A) fails as soon as
`Lm` is nonzero on one element of `XlamS` (independently of conjunct (B)). -/

theorem not_MWHypS_Gm_zero (k : ℕ) (lam : ℝ) (Lm : MState k →ₗ[ℝ] MSource k)
    (h : ∃ w ∈ XlamS k lam, Lm w ≠ 0) : ¬ MWHypS k Lm 0 lam := by
  obtain ⟨w, hw, hLw⟩ := h
  intro hM
  have := (hM.1 w hw).2
  rw [R1m_D268] at this
  simp at this
  exact hLw this

end KWMW343
