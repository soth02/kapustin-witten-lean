import Input3ProjectedMoment

open KWTargetPerturbation KWXprimeU1 Set
open KWFmu370 (St)
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound embedModeProfile)
open Input3PhysicalKernel (pt pt_height)
set_option autoImplicit false
noncomputable section
namespace Input3OriginalProjectors

noncomputable def lift (n : Label) (f g : ℝ → St) (p : Point) : St :=
  Real.cos (MWLitSpModeContract784.phase n p) • f (p 3) +
    Real.sin (MWLitSpModeContract784.phase n p) • g (p 3)

noncomputable def pair (f g : ℝ → St) (y : ℝ) : ModeState :=
  ![KWXprimeU0.flat (f y), KWXprimeU0.flat (g y)]

theorem lift_embed (n : Label) (f g : ℝ → St) :
    lift n f g = embedModeProfile n (pair f g) := by
  funext p
  apply KWXprimeU0.flat.injective
  simp [lift,embedModeProfile,pair]

theorem paired_bound {C : ℝ} (hC : 0 ≤ C) {f g : ℝ → St} (hf : ProfileBound C f) (hg : ProfileBound C g) :
    ModeProfileRhoBound C (pair f g) := by
  constructor
  · intro s hs
    apply (pi_norm_le_iff_of_nonneg hC).2
    intro i
    fin_cases i
    · simpa [pair,KWXprimeU0.norm_flat] using hf.1 s hs
    · simpa [pair,KWXprimeU0.norm_flat] using hg.1 s hs
  · intro s hs t ht hst
    have hp : 0 ≤ C*(|s-t|/s)^(1/3:ℝ) := mul_nonneg hC (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _)
    apply (pi_norm_le_iff_of_nonneg hp).2
    intro i
    fin_cases i
    · change ‖KWXprimeU0.flat (f s) - KWXprimeU0.flat (f t)‖ ≤ _
      simpa only [← map_sub,KWXprimeU0.norm_flat] using hf.2 s hs t ht hst
    · change ‖KWXprimeU0.flat (g s) - KWXprimeU0.flat (g t)‖ ≤ _
      simpa only [← map_sub,KWXprimeU0.norm_flat] using hg.2 s hs t ht hst

theorem lift_bound (n : Label) {C : ℝ} (hC : 0 ≤ C) {f g : ℝ → St}
    (hf : ProfileBound C f) (hg : ProfileBound C g) :
    KWFprime255.RhoBound (MWLitSpModeContract784.modeLiftFactor n*C) (lift n f g) := by
  rw [lift_embed]
  exact MWLitSpModeLiftRhoBoundLean790.mode_lift_rhoBound n _ C hC (paired_bound hC hf hg)

theorem scale_profile (a : ℝ) {f : ℝ → St} {C : ℝ} (hC : 0 ≤ C) (hf : ProfileBound C f) :
    ProfileBound (8*|a| *C) (fun s => (s*a) • f s) := by
  constructor
  · intro s hs
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hs.1]
    have h := mul_le_mul_of_nonneg_left (hf.1 s hs) (mul_nonneg hs.1.le (abs_nonneg a))
    exact h.trans (by nlinarith [mul_nonneg (show 0≤8-s by linarith [hs.2]) (mul_nonneg (abs_nonneg a) hC)])
  · intro s hs t ht hd
    let R := (|s-t|/s)^(1/3:ℝ)
    have hR : 0≤R := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hs.1.le) _
    have hx : dist (pt 0 s) (pt 0 t) ≤ pt 0 s 3 / 2 := by rwa [dist_same,pt_height]
    have hp : pt 0 s ∈ Q := Input3FiniteChart.chart_zero hs
    have hh := MWLitSpModeLiftRhoBoundLean790.dist_le_four_mul_rpow hp hx
    rw [dist_same,pt_height] at hh
    have de : (s*a) • f s - (t*a) • f t = (s*a) • (f s - f t) + ((s-t)*a) • f t := by module
    rw [de]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hs.1]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hs.2.le (abs_nonneg a))
      (hf.2 s hs t ht hd) (norm_nonneg _) (by positivity : 0≤4*|a|)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hh (abs_nonneg a))
      (hf.1 t ht) (norm_nonneg _) (by dsimp [R] at hR; positivity)
    exact (add_le_add h1 h2).trans_eq (by ring)

end Input3OriginalProjectors
