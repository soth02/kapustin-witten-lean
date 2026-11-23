import KerRealPlanarDbarWeyl1177
import KerRealPlanarDbarParticular1177
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Planar weak-dbar regularity, assembly (1179)

Lean form of 1174 PROOF section 3 Proposition 5 for abstract `U`, `g`: a continuous weak solution of
`dbar U = g` with `g` of class C^∞ is C^∞. The dbar spelling is the accepted 845/1177 one,
`(fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2`, written out literally throughout.

Route (accepted Written proof): for each `q0`, a bump `χ` equal to one on `closedBall q0 2`,
`h := χ * g`, `Ψ` the accepted Cauchy transform of `h` (`dbar_particular_smooth1177`,
`dbar_particular_eq1177`), `H := U - Ψ`; `H` has weakly vanishing dbar on `ball q0 1` by whole-plane
integration by parts (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, directions `1` and
`Complex.I`); `dbar_weyl1177` makes `H` smooth on the ball, so `U = Ψ + H` is C^∞ at `q0`.
-/

namespace KerRealPlanarDbarAssembly1179

open MeasureTheory Metric

/-- A directional derivative of a C^1 map `ℂ → ℂ` is continuous. -/
theorem continuous_fderiv_apply {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (v : ℂ) :
    Continuous (fun w : ℂ => fderiv ℝ f w v) :=
  (hf.continuous_fderiv le_rfl).clm_apply continuous_const

/-- A directional derivative of a compactly supported map has compact support. -/
theorem hasCompactSupport_fderiv_apply {f : ℂ → ℂ} (hf : HasCompactSupport f) (v : ℂ) :
    HasCompactSupport (fun w : ℂ => fderiv ℝ f w v) :=
  (hf.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) (by simp)

/-- Continuous times compactly supported continuous is integrable (volume on `ℂ`). -/
theorem integrable_mul_of_hasCompactSupport_right {F G : ℂ → ℂ} (hF : Continuous F)
    (hG : Continuous G) (hGc : HasCompactSupport G) :
    Integrable (fun w : ℂ => F w * G w) :=
  (hF.mul hG).integrable_of_hasCompactSupport (hGc.mul_left (f := F))

/-- Whole-plane integration by parts in the dbar spelling: for `Ψ` of class C^1 and `φ` of class
C^1 with compact support, `∫ Ψ * dbar φ = - ∫ dbar Ψ * φ`. The three integrability premises of the
Mathlib lemma are discharged from continuity and the compact support of `φ`. -/
theorem integral_mul_dbar_eq_neg (Ψ φ : ℂ → ℂ) (hΨ : ContDiff ℝ 1 Ψ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ w : ℂ, Ψ w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) =
      -∫ w : ℂ, ((fderiv ℝ Ψ w 1 + Complex.I * fderiv ℝ Ψ w Complex.I) / 2) * φ w := by
  have hv : ∀ v : ℂ, ∫ w : ℂ, Ψ w * fderiv ℝ φ w v = -∫ w : ℂ, fderiv ℝ Ψ w v * φ w := by
    intro v
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_mul_of_hasCompactSupport_right (continuous_fderiv_apply hΨ v) hφ.continuous hφc)
      (integrable_mul_of_hasCompactSupport_right hΨ.continuous (continuous_fderiv_apply hφ v)
        (hasCompactSupport_fderiv_apply hφc v))
      (integrable_mul_of_hasCompactSupport_right hΨ.continuous hφ.continuous hφc)
      (hΨ.differentiable le_rfl) (hφ.differentiable le_rfl)
  have iL : ∀ v : ℂ, Integrable (fun w : ℂ => Ψ w * fderiv ℝ φ w v) := fun v =>
    integrable_mul_of_hasCompactSupport_right hΨ.continuous (continuous_fderiv_apply hφ v)
      (hasCompactSupport_fderiv_apply hφc v)
  have iR : ∀ v : ℂ, Integrable (fun w : ℂ => fderiv ℝ Ψ w v * φ w) := fun v =>
    integrable_mul_of_hasCompactSupport_right (continuous_fderiv_apply hΨ v) hφ.continuous hφc
  have sL : (fun w : ℂ => Ψ w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2)) =
      fun w : ℂ => (1 / 2 : ℂ) * (Ψ w * fderiv ℝ φ w 1) +
        (Complex.I / 2) * (Ψ w * fderiv ℝ φ w Complex.I) := by
    funext w; ring
  have sR : (fun w : ℂ => ((fderiv ℝ Ψ w 1 + Complex.I * fderiv ℝ Ψ w Complex.I) / 2) * φ w) =
      fun w : ℂ => (1 / 2 : ℂ) * (fderiv ℝ Ψ w 1 * φ w) +
        (Complex.I / 2) * (fderiv ℝ Ψ w Complex.I * φ w) := by
    funext w; ring
  rw [sL, sR, integral_add ((iL 1).const_mul _) ((iL Complex.I).const_mul _),
    integral_add ((iR 1).const_mul _) ((iR Complex.I).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hv 1, hv Complex.I]
  ring

/-- The residual of the card: `H := U - Ψ` has weakly vanishing dbar on `ball q0 1`, when
`dbar Ψ = h` everywhere and `h = g` on `ball q0 2`. -/
theorem weak_dbar_sub_particular (U g h Ψ : ℂ → ℂ) (q0 : ℂ) (hU : Continuous U)
    (hΨ : ContDiff ℝ (↑(⊤ : ℕ∞)) Ψ)
    (hΨe : ∀ ζ : ℂ, (fderiv ℝ Ψ ζ 1 + Complex.I * fderiv ℝ Ψ ζ Complex.I) / 2 = h ζ)
    (hhg : ∀ z ∈ Metric.ball q0 2, h z = g z)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
       ∫ w : ℂ, U w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) =
         -∫ w : ℂ, g w * φ w) :
    ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball q0 1 →
      ∫ w : ℂ, (U w - Ψ w) * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) = 0 := by
  intro φ hφ hφc hsub
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le KerRealPlanarDbarParticular1177.one_le_top
  have hΨ1 : ContDiff ℝ 1 Ψ := hΨ.of_le KerRealPlanarDbarParticular1177.one_le_top
  have hdc : Continuous
      (fun w : ℂ => (fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) :=
    ((continuous_fderiv_apply hφ1 1).add
      (continuous_const.mul (continuous_fderiv_apply hφ1 Complex.I))).div_const 2
  have hds : HasCompactSupport
      (fun w : ℂ => (fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) :=
    (hφc.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : ℂ →L[ℝ] ℂ => (L 1 + Complex.I * L Complex.I) / 2) (by simp)
  have i1 := integrable_mul_of_hasCompactSupport_right hU hdc hds
  have i2 := integrable_mul_of_hasCompactSupport_right hΨ.continuous hdc hds
  have e3 : ∫ w : ℂ, ((fderiv ℝ Ψ w 1 + Complex.I * fderiv ℝ Ψ w Complex.I) / 2) * φ w =
      ∫ w : ℂ, g w * φ w := by
    congr 1
    funext w
    rw [hΨe w]
    by_cases hw : φ w = 0
    · simp [hw]
    · have hmem : w ∈ Metric.ball q0 2 :=
        Metric.ball_subset_ball (by norm_num) (hsub (subset_tsupport φ hw))
      rw [hhg w hmem]
  have hsplit : (fun w : ℂ =>
      (U w - Ψ w) * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2)) =
      fun w : ℂ => U w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) -
        Ψ w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) := by
    funext w; ring
  rw [hsplit, integral_sub i1 i2, hweak φ hφ hφc, integral_mul_dbar_eq_neg Ψ φ hΨ1 hφ1 hφc, e3]
  ring

/-- Local step: with a C^∞ compactly supported `h` equal to `g` on `ball q0 2`, `U` is C^∞ at `q0`. -/
theorem contDiffAt_of_weak_local (U g h : ℂ → ℂ) (q0 : ℂ) (hU : Continuous U)
    (hh : ContDiff ℝ (↑(⊤ : ℕ∞)) h) (hc : HasCompactSupport h)
    (hhg : ∀ z ∈ Metric.ball q0 2, h z = g z)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
       ∫ w : ℂ, U w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) =
         -∫ w : ℂ, g w * φ w) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) U q0 := by
  obtain ⟨Ψ, hΨ, hΨe⟩ : ∃ Ψ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) Ψ ∧
      ∀ ζ : ℂ, (fderiv ℝ Ψ ζ 1 + Complex.I * fderiv ℝ Ψ ζ Complex.I) / 2 = h ζ :=
    ⟨_, KerRealPlanarDbarParticular1177.dbar_particular_smooth1177 h hh hc,
      KerRealPlanarDbarParticular1177.dbar_particular_eq1177 h hh hc⟩
  have hHc : Continuous (fun w : ℂ => U w - Ψ w) := hU.sub hΨ.continuous
  obtain ⟨-, hHon⟩ := KerRealPlanarDbarWeyl1177.dbar_weyl1177 (fun w : ℂ => U w - Ψ w) q0 1
    one_pos hHc (weak_dbar_sub_particular U g h Ψ q0 hU hΨ hΨe hhg hweak)
  have hHat : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun w : ℂ => U w - Ψ w) q0 :=
    hHon.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  have hUeq : U = fun w : ℂ => Ψ w + (U w - Ψ w) := by
    funext w; ring
  rw [hUeq]
  exact hΨ.contDiffAt.add hHat

/-- TARGET (A): continuous weak solutions of `dbar U = g` with C^∞ `g` are C^∞. -/
theorem dbar_weak_solution_contDiff1179 (U g : ℂ → ℂ) (hU : Continuous U)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
       ∫ w : ℂ, U w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) =
         -∫ w : ℂ, g w * φ w) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) U := by
  rw [contDiff_iff_contDiffAt]
  intro q0
  let χ : ContDiffBump q0 := ⟨2, 3, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : ℂ => ((χ z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχc : HasCompactSupport (fun z : ℂ => ((χ z : ℝ) : ℂ)) :=
    χ.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  refine contDiffAt_of_weak_local U g (fun z : ℂ => ((χ z : ℝ) : ℂ) * g z) q0 hU (hχ.mul hg)
    (hχc.mul_right (f' := g)) ?_ hweak
  intro z hz
  have h1 : χ z = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  simp [h1]

/-- Fidelity: TARGET (A) restated verbatim (binders as in TARGET.md) closes by the theorem. -/
example (U g : ℂ → ℂ) (hU : Continuous U) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
       ∫ w : ℂ, U w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) = -∫ w : ℂ, g w * φ w) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) U :=
  dbar_weak_solution_contDiff1179 U g hU hg hweak

end KerRealPlanarDbarAssembly1179
