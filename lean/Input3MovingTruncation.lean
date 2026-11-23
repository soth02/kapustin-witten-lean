import Input3MatrixShells

open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel KWFprime255
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3Shell

def outside (p : Point) (D : ℝ) := {q : Point | 4*D < rT p q}
theorem outside_meas (p : Point) (D : ℝ) : MeasurableSet (outside p D) := trunc_measurable .. 

theorem shift_scales {p p' : Point} (hp : p ∈ KWMW268.Q0box 0) (hp' : p' ∈ KWMW268.Q0box 0)
    {D : ℝ} (h0 : 0 < D) (hD : D = rT p p') (hs : D ≤ p 3/1024) :
    0 < D / p 3 ∧ D / p 3 ≤ 1/1024 ∧ 0 < D/p' 3 ∧ 5*(D/p' 3) ≤ 8*(D/p 3) ∧ 8*(D/p 3) ≤ 3/64 := by
  have hy := pos3 hp
  have hy' := pos3 hp'
  have hδ := (div_le_iff₀ hy).mpr (show D ≤ 1/1024 * p 3 by linarith)
  have hl := (abs_le.mp (radius_coords p p').2).2
  rw [← hD] at hl
  refine ⟨div_pos h0 hy,hδ,div_pos h0 hy',?_,by linarith⟩
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hy' hy]
  nlinarith [mul_nonneg h0.le (show 0 ≤ 8*p' 3-5*p 3 by linarith)]

theorem eight_root {δ : ℝ} (hd : 0 ≤ δ) : (8*δ)^(1/3:ℝ) ≤ 2*δ^(1/3:ℝ) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤8) hd]
  have h : (8:ℝ)^(1/3:ℝ) = 2 := by
    rw [show (8:ℝ) = (2:ℝ)^((3:ℕ):ℝ) by norm_num,← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h]

theorem matrix_moving_trunc {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A C : ℝ}
    (hA : NearEstimates ζ A) (hC : NearCancellation ζ C) (i : Fin 5) {p p' : Point}
    (hp : p ∈ KWMW268.Q0box 0) (hp' : p' ∈ KWMW268.Q0box 0)
    {D : ℝ} (hD : D = rT p p') (hd : 0 < D) (hsmall : D ≤ p 3/1024) :
    IntegrableOn (near ζ i p') (outside p D) sourceMeasure ∧
    ‖∫ q in outside p D, near ζ i p' q ∂sourceMeasure‖ ≤ C+32*A := by
  let ε := D / p' 3
  have ⟨_,_,hε,he,hcap⟩ := shift_scales hp hp' hd hD hsmall
  have hy := pos3 hp'
  have heq : (5*ε)*p' 3 = 5*D := by dsimp [ε]; field_simp
  let T := {q : Point | 5*D < rT p' q}
  have hm : MeasurableSet T := trunc_measurable ..
  have hsub : T ⊆ outside p D := by
    intro q hq
    change 5*D < rT p' q at hq
    have htri := radius_triangle p' p q
    rw [radius_symm p' p,← hD] at htri
    change 4*D < rT p q
    linarith
  have hrest := matrix_annulus hζ hA i hp' (outside p D \ T) ((outside_meas ..).diff hm)
    (show 0<3*ε by dsimp [ε]; positivity) (show 3*ε<5*ε by change 0<ε at hε; linarith)
    (he.trans hcap) (by
      intro q hq _
      obtain ⟨ho,ht⟩ := hq
      change 4*D < rT p q at ho
      change ¬5*D < rT p' q at ht
      have e := radius_triangle p p' q
      rw [← hD] at e
      dsimp only [ε]
      rw [← mul_div_assoc,← mul_div_assoc]
      exact ⟨div_lt_div_of_pos_right (by linarith) hy,div_le_div_of_nonneg_right (by linarith) hy.le⟩)
  have hr := hrest.2.trans (mul_le_mul_of_nonneg_left
    (Input3NearVolume.annulus_three_five p' hy ε hε (he.trans hcap)).le hA.1)
  have htint := truncated_integrable hζ hA i hp' (e:=5*ε) (by dsimp [ε]; positivity)
  have htcan := (hC.2 i p' hp'.2 (5*ε) (by change 0<ε at hε; linarith)).2
  rw [heq] at htint htcan
  have hunion : outside p D = T ∪ (outside p D \ T) := by ext q; simp only [mem_union,mem_diff]; exact ⟨fun h => or_iff_not_imp_left.mpr (fun hn => ⟨h,hn⟩),fun h => h.elim (fun he => hsub he) And.left⟩
  have hdj : Disjoint T (outside p D \ T) := Set.disjoint_left.mpr (fun _ ht h => h.2 ht)
  rw [hunion]
  refine ⟨htint.union hrest.1,?_⟩
  rw [setIntegral_union hdj ((outside_meas ..).diff hm) htint hrest.1]
  exact (norm_add_le ..).trans ((add_le_add htcan hr).trans_eq (by ring))

end Input3Shell
