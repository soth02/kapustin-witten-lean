import XlamS343
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Integral.MeanInequalities
/-! Job 367: MISS-XBAR (320 dag). The 264 (b) weighted norm on the accepted submodule `XlamSSub k lam`
(XlamS343.lean:158): `‖u‖ = (∫⁻_{Q0box} ofReal (weightedDensity lam (T268 k u)))^(1/2)`, with
`weightedDensity lam f = rS^(-2λ-1) (|f|² + Σ_V |V f|²)` (Carriers268.lean:98-103). It is a seminorm
(triangle inequality = pointwise Euclidean triangle on the 5-vector jet + Minkowski `lintegral_Lp_add_le`),
so `XS k lam` is a seminormed ℝ-space, and `XlamBar k lam := UniformSpace.Completion (XS k lam)` is a
complete normed ℝ-space (Hausdorff quotient built in) with `XS k lam` isometric and dense in it.
Import only; no accepted module is edited. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal

namespace KWMW367
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWMW343

/-! ## Pointwise Euclidean triangle inequality for the scaled jet. -/

theorem euc_tri (F G : Fin 5 → ℝ) :
    Real.sqrt (∑ i, (F i + G i) ^ 2) ≤ Real.sqrt (∑ i, F i ^ 2) + Real.sqrt (∑ i, G i ^ 2) := by
  have hA : 0 ≤ ∑ i, F i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, G i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ F G
  rw [Real.sqrt_le_left (by positivity)]
  have hexp : ∑ i, (F i + G i) ^ 2 = ∑ i, F i ^ 2 + 2 * ∑ i, F i * G i + ∑ i, G i ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith

/-- The jet as a 5-vector of norms. -/
def jetVec (f : Point → KWA1BackgroundInteraction.State) (p : Point) : Fin 5 → ℝ :=
  Fin.cons ‖f p‖ (fun axis : Fin 4 => ‖rS (p 3) • fderiv ℝ f p (Pi.single axis 1)‖)

theorem scaledJet_eq (f : Point → KWA1BackgroundInteraction.State) (p : Point) :
    scaledJet f p = ∑ i, jetVec f p i ^ 2 := by
  simp [scaledJet, jetVec, Fin.sum_univ_succ]

theorem sqrt_jet_add {f g : Point → KWA1BackgroundInteraction.State} {p : Point}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    Real.sqrt (scaledJet (f + g) p) ≤ Real.sqrt (scaledJet f p) + Real.sqrt (scaledJet g p) := by
  have hd : fderiv ℝ (f + g) p = fderiv ℝ f p + fderiv ℝ g p := fderiv_add hf hg
  have hle : ∀ i, jetVec (f + g) p i ≤ jetVec f p i + jetVec g p i := by
    intro i
    refine Fin.cases ?_ (fun axis => ?_) i
    · simp only [jetVec, Fin.cons_zero, Pi.add_apply]; exact norm_add_le _ _
    · simp only [jetVec, Fin.cons_succ, hd, ContinuousLinearMap.add_apply, smul_add]; exact norm_add_le _ _
  have h0 : ∀ i, 0 ≤ jetVec (f + g) p i := by
    intro i; refine Fin.cases ?_ (fun axis => ?_) i <;> simp [jetVec]
  have hsum : ∑ i, jetVec (f + g) p i ^ 2 ≤ ∑ i, (jetVec f p i + jetVec g p i) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (h0 i) (hle i) 2
  rw [scaledJet_eq, scaledJet_eq f, scaledJet_eq g]
  exact (Real.sqrt_le_sqrt hsum).trans (euc_tri _ _)

theorem sqrt_wD_add {k : ℕ} {f g : Point → KWA1BackgroundInteraction.State} {p : Point}
    (hp : p ∈ Q0box k) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (lam : ℝ) :
    Real.sqrt (weightedDensity lam (f + g) p) ≤
      Real.sqrt (weightedDensity lam f p) + Real.sqrt (weightedDensity lam g p) := by
  have hw := Real.rpow_nonneg (rS_nonneg_box hp) (-2 * lam - 1)
  unfold weightedDensity
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw, Real.sqrt_mul hw, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sqrt_jet_add hf hg) (Real.sqrt_nonneg _)

/-! ## The weighted integral and its square root. -/

/-- `∫⁻_{Q0box} r^(-2λ-1) (|Tu|² + Σ_V |V Tu|²)` (264 (b) integrand, the `Xlam` finiteness clause). -/
def wI (k : ℕ) (lam : ℝ) (u : MState k) : ℝ≥0∞ :=
  ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k u) p)

/-- Pointwise amplitude `(ofReal density)^(1/2)`. -/
def amp (k : ℕ) (lam : ℝ) (u : MState k) (p : Point) : ℝ≥0∞ :=
  ENNReal.ofReal (weightedDensity lam (T268 k u) p) ^ (1 / 2 : ℝ)

/-- The weighted norm `‖u‖_{X_λ} = (wI u)^(1/2)`. -/
def wN (k : ℕ) (lam : ℝ) (u : MState k) : ℝ := (wI k lam u ^ (1 / 2 : ℝ)).toReal

theorem amp_sq (k : ℕ) (lam : ℝ) (u : MState k) (p : Point) :
    amp k lam u p ^ (2 : ℝ) = ENNReal.ofReal (weightedDensity lam (T268 k u) p) := by
  unfold amp; rw [← ENNReal.rpow_mul]; norm_num

theorem lint_amp_sq (k : ℕ) (lam : ℝ) (u : MState k) :
    ∫⁻ p in Q0box k, amp k lam u p ^ (2 : ℝ) = wI k lam u := by
  simp only [amp_sq, wI]

theorem wI_lt_top {k : ℕ} {lam : ℝ} {u : MState k} (hu : u ∈ XlamS k lam) : wI k lam u < ⊤ := hu.2.2

theorem wI_smul {k : ℕ} {lam : ℝ} (c : ℝ) {u : MState k} (hu : u ∈ XlamS k lam) :
    wI k lam (c • u) = ENNReal.ofReal (c ^ 2) * wI k lam u := by
  unfold wI
  rw [map_smul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (Q0box_meas k) (Eventually.of_forall fun p hp => ?_)
  rw [weightedDensity_smul ((hu.2.1 p hp).differentiableAt ((Q0box_open k).mem_nhds hp)),
    ENNReal.ofReal_mul (sq_nonneg c)]

theorem wN_smul {k : ℕ} {lam : ℝ} (c : ℝ) {u : MState k} (hu : u ∈ XlamS k lam) :
    wN k lam (c • u) = |c| * wN k lam u := by
  unfold wN
  rw [wI_smul c hu, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1 / 2), ENNReal.toReal_mul,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by norm_num), ENNReal.toReal_ofReal (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

theorem wN_add {k : ℕ} {lam : ℝ} {u v : MState k} (hu : u ∈ XlamS k lam) (hv : v ∈ XlamS k lam) :
    wN k lam (u + v) ≤ wN k lam u + wN k lam v := by
  have hmu : AEMeasurable (amp k lam u) (volume.restrict (Q0box k)) :=
    (weightedDensity_aemeas lam hu.2.1).pow_const _
  have hmv : AEMeasurable (amp k lam v) (volume.restrict (Q0box k)) :=
    (weightedDensity_aemeas lam hv.2.1).pow_const _
  have hpt : ∀ p ∈ Q0box k, amp k lam (u + v) p ^ (2 : ℝ) ≤ (amp k lam u + amp k lam v) p ^ (2 : ℝ) := by
    intro p hp
    have hn := (Q0box_open k).mem_nhds hp
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    simp only [amp, Pi.add_apply, map_add]
    rw [ENNReal.ofReal_rpow_of_nonneg (weightedDensity_nonneg lam _ hp) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (weightedDensity_nonneg lam _ hp) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (weightedDensity_nonneg lam _ hp) (by norm_num),
      ← ENNReal.ofReal_add (Real.rpow_nonneg (weightedDensity_nonneg lam _ hp) _)
        (Real.rpow_nonneg (weightedDensity_nonneg lam _ hp) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    exact sqrt_wD_add hp ((hu.2.1 p hp).differentiableAt hn) ((hv.2.1 p hp).differentiableAt hn) lam
  have hmono : wI k lam (u + v) ^ (1 / 2 : ℝ) ≤
      (∫⁻ p in Q0box k, (amp k lam u + amp k lam v) p ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← lint_amp_sq]
    exact ENNReal.rpow_le_rpow (setLIntegral_mono' (Q0box_meas k) hpt) (by norm_num)
  have hmink := ENNReal.lintegral_Lp_add_le hmu hmv (p := 2) (by norm_num)
  rw [lint_amp_sq, lint_amp_sq] at hmink
  have hle := hmono.trans hmink
  have htu : wI k lam u ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (wI_lt_top hu).ne
  have htv : wI k lam v ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (wI_lt_top hv).ne
  unfold wN
  rw [← ENNReal.toReal_add htu htv]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨htu, htv⟩) hle

theorem wN_nonneg (k : ℕ) (lam : ℝ) (u : MState k) : 0 ≤ wN k lam u := ENNReal.toReal_nonneg

/-! ## (a) The seminormed space `XS k lam` on the accepted submodule. -/

/-- Type synonym for the accepted submodule (no ambient Pi topology leaks in). -/
def XS (k : ℕ) (lam : ℝ) : Type := ↥(XlamSSub k lam)

instance (k : ℕ) (lam : ℝ) : AddCommGroup (XS k lam) := inferInstanceAs (AddCommGroup ↥(XlamSSub k lam))
instance (k : ℕ) (lam : ℝ) : Module ℝ (XS k lam) := inferInstanceAs (Module ℝ ↥(XlamSSub k lam))

/-- Carrier map. -/
def XS.val {k : ℕ} {lam : ℝ} (u : XS k lam) : MState k := (u : ↥(XlamSSub k lam)).1

theorem XS.mem {k : ℕ} {lam : ℝ} (u : XS k lam) : XS.val u ∈ XlamS k lam := (u : ↥(XlamSSub k lam)).2

/-- The 264 (b) weighted seminorm, as a Mathlib `AddGroupSeminorm`. -/
def wSeminorm (k : ℕ) (lam : ℝ) : AddGroupSeminorm (XS k lam) where
  toFun u := wN k lam (XS.val u)
  map_zero' := by
    have h := wN_smul (k := k) (lam := lam) 0 (XlamS_zero k lam)
    simpa [XS.val] using h
  add_le' u v := wN_add (XS.mem u) (XS.mem v)
  neg' u := by
    have h := wN_smul (-1) (XS.mem u)
    simpa [XS.val] using h

instance instSNACG (k : ℕ) (lam : ℝ) : SeminormedAddCommGroup (XS k lam) :=
  (wSeminorm k lam).toSeminormedAddCommGroup

theorem norm_XS {k : ℕ} {lam : ℝ} (u : XS k lam) : ‖u‖ = wN k lam (XS.val u) := rfl

instance instNS (k : ℕ) (lam : ℝ) : NormedSpace ℝ (XS k lam) where
  norm_smul_le c u := by
    rw [norm_XS, norm_XS, Real.norm_eq_abs]
    exact (wN_smul c (XS.mem u)).le

/-! ## (b) The completion `XlamBar k lam`. -/

/-- `X̄_λ`: the completion of `(XlamS, weighted norm)`; Mathlib's completion of a seminormed group is a
normed group, so the Hausdorff (normed) quotient is built in. -/
abbrev XlamBar (k : ℕ) (lam : ℝ) : Type := UniformSpace.Completion (XS k lam)

instance (k : ℕ) (lam : ℝ) : NormedAddCommGroup (XlamBar k lam) := inferInstance
instance (k : ℕ) (lam : ℝ) : NormedSpace ℝ (XlamBar k lam) := inferInstance

theorem XlamBar_complete (k : ℕ) (lam : ℝ) : CompleteSpace (XlamBar k lam) := inferInstance

/-- The linear isometric embedding `XlamS → X̄_λ`. -/
noncomputable def embXS (k : ℕ) (lam : ℝ) : XS k lam →ₗᵢ[ℝ] XlamBar k lam := UniformSpace.Completion.toComplₗᵢ

theorem embXS_apply {k : ℕ} {lam : ℝ} (u : XS k lam) : embXS k lam u = (u : XlamBar k lam) := rfl

theorem embXS_dense (k : ℕ) (lam : ℝ) : DenseRange (embXS k lam) :=
  UniformSpace.Completion.denseRange_coe

theorem norm_embXS {k : ℕ} {lam : ℝ} (u : XS k lam) : ‖embXS k lam u‖ = wN k lam (XS.val u) :=
  UniformSpace.Completion.norm_coe u

/-- Card (a)-(b) bundled. -/
theorem MISS_XBAR (k : ℕ) (lam : ℝ) :
    CompleteSpace (XlamBar k lam) ∧ DenseRange (embXS k lam) ∧
      ∀ u : XS k lam, ‖embXS k lam u‖ = wN k lam (XS.val u) :=
  ⟨XlamBar_complete k lam, embXS_dense k lam, norm_embXS⟩

end KWMW367
