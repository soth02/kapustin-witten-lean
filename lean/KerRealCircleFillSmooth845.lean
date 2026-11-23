import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
namespace KerRealCircleFillSmooth845

noncomputable def circleFill (R : ℝ) (H : ℂ × ℝ → ℂ) (u : ℂ × ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ theta : ℝ in (0)..(2*Real.pi),
      ((R : ℂ)*Complex.exp ((theta : ℂ)*Complex.I)-u.1)⁻¹ *
      H ((R : ℂ)*Complex.exp ((theta : ℂ)*Complex.I),u.2) *
      (Complex.I*(R : ℂ)*Complex.exp ((theta : ℂ)*Complex.I))

abbrev P := ℂ × ℝ

/-- The finite-dimensional reconstruction argument of pinned ContDiff/FiniteDimension:37-45,
specialized here so the production import boundary remains the two frozen modules. -/
theorem smooth_linear_family {n : WithTop ℕ∞} {f : P → P →L[ℝ] ℂ} {s : Set P}
    (h : ∀ y, ContDiffOn ℝ n (fun x => f x y) s) : ContDiffOn ℝ n f s := by
  let d := Module.finrank ℝ P
  have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
  let e1 : P ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq hd
  let e2 := (e1.arrowCongr (1 : ℂ ≃L[ℝ] ℂ)).trans (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e2.symm_comp_self]
  exact e2.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => h _)

noncomputable def paramDeriv (F : P × ℝ → ℂ) (z : P × ℝ) : P →L[ℝ] ℂ :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P ℝ)

theorem partial_continuous (S : Set P) (hS : IsOpen S) (F : P × ℝ → ℂ)
    (hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F (S ×ˢ univ)) :
    ContinuousOn (paramDeriv F) (S ×ˢ univ) := by
  have h := hF.fderiv_of_isOpen (hS.prod isOpen_univ) (m := (∞ : WithTop ℕ∞)) (by simp)
  exact (((ContinuousLinearMap.compL ℝ P (P × ℝ) ℂ).contDiff.comp_contDiffOn
    h).clm_apply (contDiffOn_const (c := ContinuousLinearMap.inl ℝ P ℝ))).continuousOn

theorem integral_hasFDerivAt (S : Set P) (hS : IsOpen S) (F : P × ℝ → ℂ)
    (hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F (S ×ˢ univ))
    (a b : ℝ) (p : P) (hp : p ∈ S) :
    Integrable (fun t => paramDeriv F (p,t)) (volume.restrict (Icc a b)) ∧
    HasFDerivAt (fun q : P => ∫ t in Icc a b, F (q,t))
      (∫ t in Icc a b, paramDeriv F (p,t)) p := by
  have hc := partial_continuous S hS F hF
  have slice {E : Type} [TopologicalSpace E] (G : P × ℝ → E)
      (hG : ContinuousOn G (S ×ˢ univ)) (q : P) (hq : q ∈ S) :
      Continuous (fun t : ℝ => G (q,t)) := by
    exact continuous_iff_continuousOn_univ.mpr
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn (by
        intro t ht; exact ⟨hq, mem_univ t⟩))
  have hint := (slice (paramDeriv F) hc p hp).integrableOn_Icc (μ := volume) (a := a) (b := b)
  refine ⟨hint, ?_⟩
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hp)
  have hclosed : closedBall p (d/2) ⊆ S := by
    intro q hq
    apply hsub
    exact lt_of_le_of_lt (mem_closedBall.mp hq) (by linarith)
  have hcompact := (isCompact_closedBall p (d/2)).prod (isCompact_Icc (a := a) (b := b))
  have hc' : ContinuousOn (paramDeriv F) (closedBall p (d/2) ×ˢ Icc a b) :=
    hc.mono (Set.prod_mono hclosed (subset_univ _))
  obtain ⟨C, hC⟩ := (hcompact.image_of_continuousOn hc').isBounded.exists_norm_le
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (μ := volume.restrict (Icc a b))
    (F := fun q t => F (q,t)) (F' := fun q t => paramDeriv F (q,t))
    (x₀ := p) (ε := d/2) (bound := fun _ => C)
    (half_pos hd)
  · filter_upwards [hS.mem_nhds hp] with q hq
    exact (slice F hF.continuousOn q hq).aestronglyMeasurable.restrict
  · exact (slice F hF.continuousOn p hp).integrableOn_Icc
  · exact hint.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    intro q hq
    exact hC _ (mem_image_of_mem _ ⟨ball_subset_closedBall hq, ht⟩)
  · exact integrable_const C
  · exact Eventually.of_forall fun t q hq => by
      have hqp : q ∈ S := hclosed (ball_subset_closedBall hq)
      have hfd := (hF.contDiffAt ((hS.prod isOpen_univ).mem_nhds
        (show (q,t) ∈ S ×ˢ univ from ⟨hqp, mem_univ t⟩))).differentiableAt (by simp)
      have hchart : HasFDerivAt (fun v : P => (v,t))
          (ContinuousLinearMap.inl ℝ P ℝ) q :=
        (hasFDerivAt_id q).prodMk (hasFDerivAt_const t q)
      exact hfd.hasFDerivAt.comp q hchart

theorem integral_contDiffOn_nat (n : ℕ) (S : Set P) (hS : IsOpen S)
    (F : P × ℝ → ℂ) (hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F (S ×ˢ univ))
    (a b : ℝ) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun q : P => ∫ t in Icc a b, F (q,t)) S := by
  have hdiff : DifferentiableOn ℝ (fun q : P => ∫ t in Icc a b, F (q,t)) S := by
    intro p hp
    exact (integral_hasFDerivAt S hS F hF a b p hp).2.differentiableAt.differentiableWithinAt
  induction n generalizing F with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr
    refine ⟨hdiff, ?_, smooth_linear_family ?_⟩
    · intro hn; simp at hn
    · intro y
      have hG : ContDiffOn ℝ (∞ : WithTop ℕ∞)
          (fun z : P × ℝ => fderiv ℝ F z (y,0)) (S ×ˢ univ) :=
        (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const
      have hi := ih (fun z : P × ℝ => fderiv ℝ F z (y,0)) hG (by
        intro p hp
        exact (integral_hasFDerivAt S hS _ hG a b p hp).2.differentiableAt.differentiableWithinAt)
      apply hi.congr
      intro p hp
      obtain ⟨hint, hd⟩ := integral_hasFDerivAt S hS F hF a b p hp
      rw [hd.fderiv, ContinuousLinearMap.integral_apply hint y]
      rfl

theorem integral_contDiffOn (S : Set P) (hS : IsOpen S)
    (F : P × ℝ → ℂ) (hF : ContDiffOn ℝ (∞ : WithTop ℕ∞) F (S ×ˢ univ))
    (a b : ℝ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q : P => ∫ t in Icc a b, F (q,t)) S :=
  contDiffOn_infty.mpr fun n => integral_contDiffOn_nat n S hS F hF a b

theorem circle_norm (R theta : ℝ) (hR : 0 ≤ R) :
    ‖(R : ℂ) * Complex.exp ((theta : ℂ) * Complex.I)‖ = R := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR]

theorem denominator_margin (R r : ℝ) (hR : 0 ≤ R) (theta : ℝ) (a : ℂ)
    (ha : ‖a‖ ≤ r) :
    R-r ≤ ‖(R : ℂ)*Complex.exp ((theta : ℂ)*Complex.I)-a‖ := by
  have h := norm_sub_norm_le ((R : ℂ)*Complex.exp ((theta : ℂ)*Complex.I)) a
  rw [circle_norm R theta hR] at h
  linarith

theorem circleFill_contDiffOn (R : ℝ) (hR : 0<R) (J : Set ℝ) (hJ : IsOpen J)
    (H : ℂ × ℝ → ℂ)
    (hH : ContDiffOn ℝ (∞ : WithTop ℕ∞) H {u | u.1 ≠ 0 ∧ ‖u.1‖<2*R ∧ u.2 ∈ J}) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (circleFill R H) {u | ‖u.1‖<R ∧ u.2 ∈ J} := by
  let S : Set P := {u | ‖u.1‖ < R ∧ u.2 ∈ J}
  have hS : IsOpen S := (isOpen_lt (continuous_fst.norm) continuous_const).inter
    (hJ.preimage continuous_snd)
  let c : (P × ℝ) → ℂ := fun z => (R : ℂ)*Complex.exp ((z.2 : ℂ)*Complex.I)
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) c := by
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  have hcn (z : P × ℝ) : ‖c z‖ = R := circle_norm R z.2 hR.le
  have hne (z : P × ℝ) (hz : z ∈ S ×ˢ univ) : c z - z.1.1 ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp he
    have := hcn z
    rw [heq] at this
    exact (ne_of_lt hz.1.1) this
  have hmap : MapsTo (fun z : P × ℝ => (c z,z.1.2)) (S ×ˢ univ)
      {u | u.1 ≠ 0 ∧ ‖u.1‖ < 2*R ∧ u.2 ∈ J} := by
    intro z hz
    refine ⟨?_, ?_, hz.1.2⟩
    · intro he
      change c z = 0 at he
      have := hcn z
      rw [he, norm_zero] at this
      linarith
    · rw [hcn]; linarith
  have hF : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z : P × ℝ => (c z-z.1.1)⁻¹ * H (c z,z.1.2) * (Complex.I*c z))
      (S ×ˢ univ) := by
    exact (((hc.contDiffOn.sub (contDiff_fst.fst.contDiffOn)).inv hne).mul
      (hH.comp (hc.contDiffOn.prodMk (contDiff_fst.snd.contDiffOn)) hmap)).mul
        (contDiffOn_const.mul hc.contDiffOn)
  have hi := contDiffOn_const.mul (integral_contDiffOn S hS _ hF 0 (2*Real.pi))
    (f := fun _ : P => ((2*(Real.pi : ℂ)*Complex.I)⁻¹))
  convert hi using 1
  funext u
  simp only [circleFill, intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi),
    ← integral_Icc_eq_integral_Ioc]
  congr 2
  funext theta
  dsimp [c]
  ring
end KerRealCircleFillSmooth845
