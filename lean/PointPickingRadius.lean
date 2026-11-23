import PointPickingGeometry

/-! The radius absorbs the bounded potential and the quadratic term by
local kernel mass. No Young inequality or fractional field interpolation. -/
set_option autoImplicit false
noncomputable section
namespace KWPointPicking

def adaptiveRadius (delta d M T : ℝ) : ℝ := delta*d/(1+M+T)

theorem adaptive_radius_properties (delta d M K T : ℝ)
    (hdelta : 0<delta) (hdelta2 : delta≤1/2)
    (hd : 0<d) (hdR : d≤3/16) (hM : 0≤M) (hK : 0≤K)
    (hT : T=d*K) :
    0<adaptiveRadius delta d M T ∧
      adaptiveRadius delta d M T≤d/2 ∧
      adaptiveRadius delta d M T*K≤delta ∧
      adaptiveRadius delta d M T*M≤delta*(3/16) ∧
      d/adaptiveRadius delta d M T=(1+M+T)/delta ∧
      adaptiveRadius delta d M T≤1 := by
  have hT0 : 0≤T := by rw [hT]; positivity
  have hden : 0<1+M+T := by positivity
  have hr : 0<adaptiveRadius delta d M T := div_pos (mul_pos hdelta hd) hden
  have hrd : adaptiveRadius delta d M T≤d/2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hd.le hM,mul_nonneg hd.le hT0]
  have hrK : adaptiveRadius delta d M T*K≤delta := by
    unfold adaptiveRadius
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    rw [mul_assoc,←hT]
    nlinarith [mul_nonneg hdelta.le hM]
  have hrM0 : adaptiveRadius delta d M T*M≤delta*d := by
    unfold adaptiveRadius
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    have hh := mul_nonneg (mul_nonneg hdelta.le hd.le) hT0
    nlinarith
  have hrM : adaptiveRadius delta d M T*M≤delta*(3/16) :=
    hrM0.trans (mul_le_mul_of_nonneg_left hdR hdelta.le)
  have hinv : d/adaptiveRadius delta d M T=(1+M+T)/delta := by
    unfold adaptiveRadius
    field_simp [hden.ne',hdelta.ne',hd.ne']
    ring
  exact ⟨hr,hrd,hrK,hrM,hinv,by linarith⟩

theorem local_nonlinear_absorption (C delta d M K T : ℝ)
    (hC : 0≤C) (hdelta : 0<delta) (hdelta2 : delta≤1/2)
    (hsmall : C*delta≤1/8) (hd : 0<d) (hdR : d≤3/16)
    (hM : 0≤M) (hK : 0≤K) (hT : T=d*K) :
    C*adaptiveRadius delta d M T*(M*K+K^2)≤K/4 := by
  obtain ⟨hr,hrd,hrK,hrM,hinv,hr1⟩ :=
    adaptive_radius_properties delta d M K T hdelta hdelta2 hd hdR hM hK hT
  have hrM' : adaptiveRadius delta d M T*M≤delta := by
    nlinarith
  have hsum : adaptiveRadius delta d M T*M+adaptiveRadius delta d M T*K≤2*delta := by
    linarith
  calc
    _ = C*(adaptiveRadius delta d M T*M+adaptiveRadius delta d M T*K)*K := by ring
    _ ≤ C*(2*delta)*K := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum hC) hK
    _ ≤ K/4 := by nlinarith [mul_le_mul_of_nonneg_right hsmall hK]

end KWPointPicking
