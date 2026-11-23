import Deficiency1417
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped ComplexConjugate ComplexInnerProductSpace NNReal
namespace Deficiency1417
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem shift_norm_sq (S : H →ₗ.[ℂ] H) (hs : S.IsFormalAdjoint S)
    (c : ℂ) (hc : c.re = 0) (w : S.domain) :
    ‖shift S c w‖ ^ 2 = ‖S w‖ ^ 2 + ‖c‖ ^ 2 * ‖(w : H)‖ ^ 2 := by
  have him : (⟪S w, (w : H)⟫).im = 0 := by
    have hh := congrArg Complex.im (hs w w)
    rw [← inner_conj_symm (w : H) (S w)] at hh
    simp only [Complex.conj_im] at hh
    linarith
  change ‖S w - c • (w : H)‖ ^ 2 = _
  rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, mul_pow]
  change ‖S w‖ ^ 2 - 2 * (c * ⟪S w, (w : H)⟫).re +
    ‖c‖ ^ 2 * ‖(w : H)‖ ^ 2 = _
  simp only [Complex.mul_re, hc, him, mul_zero, zero_mul, sub_zero, zero_sub]

noncomputable def graphShift (S : H →ₗ.[ℂ] H) (c : ℂ) : S.graph →L[ℂ] H :=
  ((ContinuousLinearMap.snd ℂ H H) - c • ContinuousLinearMap.fst ℂ H H).comp
    S.graph.subtypeL

theorem shifted_range_closed (S : H →ₗ.[ℂ] H) (hclosed : S.IsClosed)
    (hs : S.IsFormalAdjoint S) (c : ℂ) (hc : c.re = 0) (hne : c.im ≠ 0) :
    IsClosed (Set.range (shift S c)) := by
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr (by
    intro h; apply hne; simpa [h])
  letI : CompleteSpace S.graph := hclosed.completeSpace_coe
  let K : ℝ≥0 := ⟨1 + ‖c‖⁻¹, by positivity⟩
  have bound : ∀ p : S.graph, ‖p‖ ≤ (K : ℝ) * ‖graphShift S c p‖ := by
    intro p
    obtain ⟨w, hw⟩ := S.mem_graph_iff'.mp p.property
    have hn := shift_norm_sq S hs c hc w
    have h1 : ‖S w‖ ≤ ‖shift S c w‖ := by
      nlinarith [sq_nonneg (‖c‖ * ‖(w : H)‖), norm_nonneg (S w), norm_nonneg (shift S c w)]
    have h2 : ‖c‖ * ‖(w : H)‖ ≤ ‖shift S c w‖ := by
      nlinarith [sq_nonneg ‖S w‖, norm_nonneg (w : H), norm_nonneg (shift S c w)]
    have h3 : ‖(w : H)‖ ≤ ‖c‖⁻¹ * ‖shift S c w‖ := by
      exact (le_div_iff₀ hcn).2 (by simpa [mul_comm] using h2) |>.trans_eq (by rw [div_eq_inv_mul])
    change ‖(p : H × H)‖ ≤ (1 + ‖c‖⁻¹) * ‖(p : H × H).2 - c • (p : H × H).1‖
    rw [← hw, Prod.norm_def]
    change max ‖(w : H)‖ ‖S w‖ ≤ (1 + ‖c‖⁻¹) * ‖shift S c w‖
    apply max_le
    · nlinarith [norm_nonneg (shift S c w), inv_nonneg.mpr hcn.le]
    · nlinarith [norm_nonneg (shift S c w), inv_nonneg.mpr hcn.le]
  have hr := (graphShift S c).antilipschitz_of_bound bound |>.isClosed_range
    (graphShift S c).uniformContinuous
  have eqr : Set.range (graphShift S c) = Set.range (shift S c) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨w, hw⟩ := S.mem_graph_iff'.mp p.property
      exact ⟨w, by change S w - c • (w : H) = (p : H × H).2 - c • (p : H × H).1; rw [← hw]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨((w : H), S w), S.mem_graph w⟩, rfl⟩
  rwa [eqr] at hr

end Deficiency1417
