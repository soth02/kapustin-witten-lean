import PointPickingRadius

/-! Quantitative absorption after the actual local kernel estimate. The
smallness threshold and radius parameter are chosen before the field. -/
set_option autoImplicit false
noncomputable section
namespace KWPointPicking

theorem absorb_at_adaptive_radius (C delta d M K T a F : ℝ)
    (hC : 0≤C) (hdelta : 0<delta) (hdelta2 : delta≤1/2)
    (hsmall : C*delta≤1/8) (hd : 0<d) (hdR : d≤3/16)
    (hM : 0≤M) (hK : 0≤K) (hT : T=d*K)
    (ha : 0≤a) (hF : 0≤F) (haSmall : (2*C/delta)*a≤1/2)
    (hlocal : K≤C*a/adaptiveRadius delta d M T+
      C*adaptiveRadius delta d M T*(M*K+K^2)+
      C*(adaptiveRadius delta d M T)^(1/3:ℝ)*F) :
    T≤(4*C/delta)*(1+M)*a+4*C*F := by
  let r := adaptiveRadius delta d M T
  obtain ⟨hr,hrd,hrK,hrM,hinv,hr1⟩ :=
    adaptive_radius_properties delta d M K T hdelta hdelta2 hd hdR hM hK hT
  have hnonlinear := local_nonlinear_absorption C delta d M K T
    hC hdelta hdelta2 hsmall hd hdR hM hK hT
  have hrpow : (adaptiveRadius delta d M T)^(1/3:ℝ)≤1 :=
    Real.rpow_le_one hr.le hr1 (by norm_num)
  have hforcing : C*(adaptiveRadius delta d M T)^(1/3:ℝ)*F≤C*F := by
    calc
      _ ≤ C*1*F := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow hC) hF
      _ = _ := by ring
  have hfirst0 : 0≤C*a/adaptiveRadius delta d M T := by positivity
  have hsimple : K≤2*(C*a/adaptiveRadius delta d M T+C*F) := by
    nlinarith
  have htimes := mul_le_mul_of_nonneg_left hsimple hd.le
  have hscale : d*(2*(C*a/adaptiveRadius delta d M T+C*F))=
      (2*C/delta)*(1+M+T)*a+2*C*d*F := by
    have he : d/adaptiveRadius delta d M T=(1+M+T)/delta := hinv
    calc
      _ = 2*C*a*(d/adaptiveRadius delta d M T)+2*C*d*F := by ring
      _ = _ := by rw [he]; ring
  rw [hscale,←hT] at htimes
  have hT0 : 0≤T := by rw [hT]; positivity
  have hTa : (2*C/delta)*T*a≤T/2 := by
    have hh := mul_le_mul_of_nonneg_right haSmall hT0
    nlinarith
  have hd1 : d≤1 := by linarith
  have hforce_d : 2*C*d*F≤2*C*F := by
    nlinarith [mul_le_mul_of_nonneg_right hd1 (mul_nonneg hC hF)]
  calc
    T ≤ 2*((2*C/delta)*(1+M)*a+2*C*F) := by
      nlinarith only [htimes,hTa,hforce_d]
    _ = _ := by ring

def radiusParameter (C : ℝ) : ℝ := 1/(8*(C+1))
def smallnessThreshold (C : ℝ) : ℝ := radiusParameter C/(4*(C+1))

theorem absorption_parameters (C : ℝ) (hC : 0≤C) :
    0<radiusParameter C ∧ radiusParameter C≤1/2 ∧
      C*radiusParameter C≤1/8 ∧ 0<smallnessThreshold C ∧
      ∀a : ℝ,0≤a → a≤smallnessThreshold C →
        (2*C/radiusParameter C)*a≤1/2 := by
  have hden : 0<8*(C+1) := by positivity
  have hd : 0<radiusParameter C := one_div_pos.mpr hden
  have hd2 : radiusParameter C≤1/2 := by
    unfold radiusParameter
    apply (div_le_iff₀ hden).mpr
    linarith
  have hCd : C*radiusParameter C≤1/8 := by
    unfold radiusParameter
    rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    linarith
  have he : 0<smallnessThreshold C := div_pos hd (by positivity)
  refine ⟨hd,hd2,hCd,he,?_⟩
  intro a ha has
  have hden4 : 0<4*(C+1) := by positivity
  have hsmall : a*(4*(C+1))≤radiusParameter C :=
    (le_div_iff₀ hden4).mp has
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hd).mpr
  nlinarith

theorem adaptive_estimate_constants (C : ℝ) (hC : 0≤C) :
    ∃delta eta B : ℝ,0<delta ∧ delta≤1/2 ∧ 0<eta ∧ 0≤B ∧
      ∀d M K T a F : ℝ,0<d → d≤3/16 → 0≤M → 0≤K → T=d*K →
      0≤a → a≤eta → 0≤F →
      K≤C*a/adaptiveRadius delta d M T+
        C*adaptiveRadius delta d M T*(M*K+K^2)+
        C*(adaptiveRadius delta d M T)^(1/3:ℝ)*F →
      T≤B*(1+M)*(a+F) := by
  obtain ⟨hd,hd2,hCd,he,hsmall⟩ := absorption_parameters C hC
  let B := 4*C/radiusParameter C+4*C
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨radiusParameter C,smallnessThreshold C,B,hd,hd2,he,hB,?_⟩
  intro d M K T a F hdp hdR hM hK hT ha hae hF hlocal
  have ht := absorb_at_adaptive_radius C (radiusParameter C) d M K T a F
    hC hd hd2 hCd hdp hdR hM hK hT ha hF (hsmall a ha hae) hlocal
  have hD : 0≤4*C/radiusParameter C := by positivity
  have hMF : 0≤M*F := mul_nonneg hM hF
  have hMa : 0≤M*a := mul_nonneg hM ha
  have hbound : (4*C/radiusParameter C)*(1+M)*a+4*C*F≤B*(1+M)*(a+F) := by
    dsimp [B]
    nlinarith [mul_nonneg hD hF,mul_nonneg hD hMF,
      mul_nonneg hC ha,mul_nonneg hC hMa,mul_nonneg hC hMF]
  exact ht.trans hbound

end KWPointPicking
