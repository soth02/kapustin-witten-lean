import TruncatedNewtonMean

/-! One actual scaled cutoff covers both near regions without differentiating
the scalar source. The constants 4, 12, and 13 come from the fixed cutoff radii. -/
noncomputable section
set_option autoImplicit false
namespace KWNewtonNearCutoff
open KWA3ScalarRescaleDefs Set Metric
open KWTruncatedNewton

def nearCutoff (chi : Spatial→ℝ) (x y z : Spatial) : ℝ :=
  scaledCutoff chi (64*dist x y) (z-y)

theorem inverse_smul_norm (lambda : ℝ) (hl : 0<lambda) (z : Spatial) :
    ‖lambda⁻¹ • z‖=‖z‖/lambda := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hl),div_eq_mul_inv,mul_comm]

theorem scaled_support_norm (chi : Spatial→ℝ) (lambda R : ℝ) (hl : 0<lambda)
    (hs : tsupport chi⊆ball 0 R) (z : Spatial) (hz : scaledCutoff chi lambda z≠0) :
    ‖z‖<lambda*R := by
  have hm : lambda⁻¹ • z∈ball (0:Spatial) R := hs (subset_closure hz)
  have hn : ‖z‖/lambda<R := by
    simpa only [mem_ball,dist_zero_right,inverse_smul_norm lambda hl] using hm
  exact ((div_lt_iff₀ hl).mp hn).trans_eq (mul_comm R lambda)

theorem scaled_plateau (chi : Spatial→ℝ) (lambda r : ℝ) (hl : 0<lambda)
    (ho : ∀z∈ball (0:Spatial) r,chi z=1) (z : Spatial) (hz : ‖z‖<lambda*r) :
    scaledCutoff chi lambda z=1 := by
  apply ho
  rw [mem_ball,dist_zero_right,inverse_smul_norm lambda hl]
  apply (div_lt_iff₀ hl).mpr
  simpa only [mul_comm] using hz

theorem near_cutoff_continuous (chi : Spatial→ℝ) (hc : Continuous chi) (x y : Spatial) :
    Continuous (nearCutoff chi x y) :=
  (scaled_cutoff_continuous chi hc (64*dist x y)).comp
    (continuous_id.sub continuous_const)

theorem near_cutoff_bound (chi : Spatial→ℝ) (D : ℝ) (hc : ∀z,|chi z|≤D)
    (x y z : Spatial) : |nearCutoff chi x y z|≤D := hc _

theorem near_cutoff_support_y (chi : Spatial→ℝ)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (x y : Spatial) (hxy : 0<dist x y) (z : Spatial) (hz : nearCutoff chi x y z≠0) :
    ‖z-y‖<12*dist x y := by
  have h := scaled_support_norm chi (64*dist x y) (3/16) (by positivity) hs (z-y) hz
  nlinarith

theorem near_cutoff_support_x (chi : Spatial→ℝ)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (x y : Spatial) (hxy : 0<dist x y) (z : Spatial) (hz : nearCutoff chi x y z≠0) :
    ‖z-x‖<13*dist x y := by
  have h := near_cutoff_support_y chi hs x y hxy z hz
  have ht : ‖z-x‖≤‖z-y‖+dist x y := by
    simpa only [dist_eq_norm] using dist_triangle_right z x y
  linarith

theorem near_cutoff_plateau (chi : Spatial→ℝ)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (x y : Spatial) (hxy : 0<dist x y) (z : Spatial) (hz : ‖z-y‖<4*dist x y) :
    nearCutoff chi x y z=1 := by
  apply scaled_plateau chi (64*dist x y) (1/16) (by positivity) ho (z-y)
  nlinarith

theorem near_cutoff_complement_support (chi : Spatial→ℝ)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1)
    (x y : Spatial) (hxy : 0<dist x y) (z : Spatial)
    (hz : 1-nearCutoff chi x y z≠0) : 4*dist x y≤‖z-y‖ := by
  by_contra hn
  have he := near_cutoff_plateau chi ho x y hxy z (lt_of_not_ge hn)
  exact hz (by rw [he,sub_self])

theorem near_cutoff_complement_bound (chi : Spatial→ℝ) (D : ℝ)
    (hc : ∀z,|chi z|≤D) (x y z : Spatial) :
    |1-nearCutoff chi x y z|≤1+D := by
  have h := abs_sub (1:ℝ) (nearCutoff chi x y z)
  rw [abs_one] at h
  exact h.trans (add_le_add_left (near_cutoff_bound chi D hc x y z) 1)

end KWNewtonNearCutoff
