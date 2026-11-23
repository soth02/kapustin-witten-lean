import Adapter644R277
import JPrime345R277
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace ComplexInnerProductSpace RealInnerProductSpace

namespace Input2RealTemporalProductAbsolute048

/-- The time scalar is transported by a genuine continuous linear map. -/
theorem scalar_smul_const_memLp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {c : ℝ → ℝ} (hc : MemLp c 2 (volume : Measure ℝ))
    (a : E) : MemLp (fun t => (c t : ℂ) • a) 2 (volume : Measure ℝ) := by
  exact ((ContinuousLinearMap.id ℂ ℂ).smulRight a).comp_memLp' hc.ofReal

/-- Actual time test, with no orthogonality assumption and no spatial reality used. -/
theorem hY (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (w : KWHx612.testSpace) :
    let a : KWSzaHtail258.Carrier KWSeamm280.muX := KWHx644.testEquiv w
    let b := KWHx644.T_d d hs (KWHx644.testEquiv w)
    let Y : ℝ → KWSzaHtail258.Carrier KWSeamm280.muX :=
      fun t => ((deriv phi t : ℝ) : ℂ) • a + (phi t : ℂ) • b
    MemLp Y 2 (volume : Measure ℝ) := by
  dsimp only
  exact (scalar_smul_const_memLp
    ((hphi.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv) _).add
    (scalar_smul_const_memLp (hphi.continuous.memLp_of_hasCompactSupport hc) _)

/-- Tensor membership follows from the integrable product of squared norms. -/
theorem tensor_memLp {c : ℝ → ℂ} (hc : MemLp c 2 (volume : Measure ℝ))
    {v : KWSeamm280.X3 → KWSzaHtail258.CValue} (hv : MemLp v 2 KWSeamm280.muX) :
    MemLp (fun tx : ℝ × KWSeamm280.X3 => c tx.1 • v tx.2) 2
      ((volume : Measure ℝ).prod KWSeamm280.muX) := by
  apply (memLp_two_iff_integrable_sq_norm (hc.1.fst.smul hv.1.snd)).mpr
  simpa only [norm_smul, mul_pow] using hc.norm.integrable_sq.mul_prod hv.norm.integrable_sq

/-- Raw transported output, without choosing a jointly measurable double selector. -/
theorem hH (f : KWA3OutputL2.OutputL2) :
    let H : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      KWSzaHxJ2282.piTCLM
        ((f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm tx))
    MemLp H 2 ((volume : Measure ℝ).prod KWSeamm280.muX) := by
  exact KWSzaHxJ2282.piTCLM.comp_memLp' ((Lp.memLp f).comp_measurePreserving
    (MeasurePreserving.symm KWSeamm280.eT KWSeamm280.eT_mp))

/-- The raw physical action already has L2 membership through the accepted adapter. -/
theorem hZ (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (w : KWHx612.testSpace) :
    let Z : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      ((deriv phi tx.1 : ℝ) : ℂ) • w.val tx.2 +
        (phi tx.1 : ℂ) • KWHx608.action603 d w.val tx.2
    MemLp Z 2 ((volume : Measure ℝ).prod KWSeamm280.muX) := by
  have hv := KWHx612.test_memLp w.val w.property
  have hb : MemLp (KWHx608.action603 d w.val) 2 KWSeamm280.muX :=
    (Lp.memLp (KWHx644.T_d d hs (KWHx644.testEquiv w))).ae_eq (KWHx644.T_d_rep d hs w)
  dsimp only
  exact (tensor_memLp
    ((hphi.continuous_deriv (by simp)).memLp_of_hasCompactSupport hc.deriv).ofReal hv).add
    (tensor_memLp (hphi.continuous.memLp_of_hasCompactSupport hc).ofReal hb)

/-- Generic complex Hilbert L2 pairing, stated on raw measurable representatives. -/
theorem l2_pair_integrable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (mu : Measure α) {F G : α → E}
    (hF : MemLp F 2 mu) (hG : MemLp G 2 mu) :
    Integrable (fun x => ⟪F x, G x⟫_ℂ) mu := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hF.toLp F) (hG.toLp G)).congr
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Sharp absolute estimate: scalar L2 Cauchy-Schwarz on the two norm functions. -/
theorem l2_pair_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (mu : Measure α) {F G : α → E}
    (hF : MemLp F 2 mu) (hG : MemLp G 2 mu) :
    (∫ x, ‖⟪F x, G x⟫_ℂ‖ ∂mu) ≤ ‖hF.toLp F‖ * ‖hG.toLp G‖ := by
  let A := hF.norm.toLp (fun x => ‖F x‖)
  let B := hG.norm.toLp (fun x => ‖G x‖)
  have he : (fun x => ⟪A x, B x⟫_ℝ) =ᵐ[mu] (fun x => ‖F x‖ * ‖G x‖) := by
    filter_upwards [hF.norm.coeFn_toLp, hG.norm.coeFn_toLp] with x hx hy
    simp only [A, B] at *
    rw [hx, hy]
    simp [RCLike.inner_apply, mul_comm]
  have hi : Integrable (fun x => ‖F x‖ * ‖G x‖) mu :=
    (L2.integrable_inner (𝕜 := ℝ) A B).congr he
  have heq : (∫ x, ‖F x‖ * ‖G x‖ ∂mu) = ⟪A, B⟫_ℝ := by
    rw [L2.inner_def]
    exact (integral_congr_ae he).symm
  have hA : ‖A‖ = ‖hF.toLp F‖ := by simp only [A, Lp.norm_toLp, eLpNorm_norm]
  have hB : ‖B‖ = ‖hG.toLp G‖ := by simp only [B, Lp.norm_toLp, eLpNorm_norm]
  calc
    (∫ x, ‖⟪F x, G x⟫_ℂ‖ ∂mu) ≤ ∫ x, ‖F x‖ * ‖G x‖ ∂mu :=
      integral_mono (l2_pair_integrable mu hF hG).norm hi
        (fun x => norm_inner_le_norm (F x) (G x))
    _ = ⟪A, B⟫_ℝ := heq
    _ ≤ ‖A‖ * ‖B‖ := real_inner_le_norm A B
    _ = ‖hF.toLp F‖ * ‖hG.toLp G‖ := by rw [hA, hB]

theorem temporal_integrable (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (f : KWA3OutputL2.OutputL2) (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (w : KWHx612.testSpace) :
    let a : KWSzaHtail258.Carrier KWSeamm280.muX := KWHx644.testEquiv w
    let b := KWHx644.T_d d hs (KWHx644.testEquiv w)
    let g := KWSzaHtail258.repOf KWSeamm280.muX KWJPrime345.Jp f
    let Y : ℝ → KWSzaHtail258.Carrier KWSeamm280.muX :=
      fun t => ((deriv phi t : ℝ) : ℂ) • a + (phi t : ℂ) • b
    Integrable (fun t => ⟪g t, Y t⟫_ℂ) (volume : Measure ℝ) := by
  exact l2_pair_integrable volume (Lp.memLp _) (hY d hs phi hphi hc w)

theorem product_integrable (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (f : KWA3OutputL2.OutputL2) (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (w : KWHx612.testSpace) :
    let H : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      KWSzaHxJ2282.piTCLM
        ((f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm tx))
    let Z : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      ((deriv phi tx.1 : ℝ) : ℂ) • w.val tx.2 +
        (phi tx.1 : ℂ) • KWHx608.action603 d w.val tx.2
    Integrable (fun tx => ⟪H tx, Z tx⟫_ℂ) ((volume : Measure ℝ).prod KWSeamm280.muX) := by
  exact l2_pair_integrable _ (hH f) (hZ d hs phi hphi hc w)

theorem temporal_bound (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (f : KWA3OutputL2.OutputL2) (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (w : KWHx612.testSpace) :
    let a : KWSzaHtail258.Carrier KWSeamm280.muX := KWHx644.testEquiv w
    let b := KWHx644.T_d d hs (KWHx644.testEquiv w)
    let g := KWSzaHtail258.repOf KWSeamm280.muX KWJPrime345.Jp f
    let Y : ℝ → KWSzaHtail258.Carrier KWSeamm280.muX :=
      fun t => ((deriv phi t : ℝ) : ℂ) • a + (phi t : ℂ) • b
    (∫ t, ‖⟪g t, Y t⟫_ℂ‖ ∂(volume : Measure ℝ)) ≤
      ‖g‖ * ‖(hY d hs phi hphi hc w).toLp Y‖ := by
  dsimp only
  simpa only [Lp.toLp_coeFn] using
    l2_pair_bound volume (Lp.memLp (KWSzaHtail258.repOf KWSeamm280.muX KWJPrime345.Jp f))
      (hY d hs phi hphi hc w)

theorem product_bound (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (f : KWA3OutputL2.OutputL2) (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (w : KWHx612.testSpace) :
    let H : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      KWSzaHxJ2282.piTCLM
        ((f : KWTargetPerturbation.Point → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm tx))
    let Z : ℝ × KWSeamm280.X3 → KWSzaHtail258.CValue := fun tx =>
      ((deriv phi tx.1 : ℝ) : ℂ) • w.val tx.2 +
        (phi tx.1 : ℂ) • KWHx608.action603 d w.val tx.2
    (∫ tx, ‖⟪H tx, Z tx⟫_ℂ‖ ∂((volume : Measure ℝ).prod KWSeamm280.muX)) ≤
      ‖(hH f).toLp H‖ * ‖(hZ d hs phi hphi hc w).toLp Z‖ := by
  exact l2_pair_bound _ (hH f) (hZ d hs phi hphi hc w)

end Input2RealTemporalProductAbsolute048
