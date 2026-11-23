import Input3CubeReconstruction
import Carriers268

open Function MeasureTheory Set CubeOrthogonality1160
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodSeparation

abbrev Space := Fin 3 → ℝ
abbrev Label := Fin 3 → ℤ

/-- True positive-character coefficients relative to the volume of the
period cell. The reconstruction character has the opposite sign. -/
def coefficient (a : ℝ) (f : Space → ℂ) (n : Label) : ℂ :=
  (((2*a)^3 : ℝ)⁻¹ : ℝ) * ∫ r in Q a, phase a n r * f r

theorem phase_scaled {a : ℝ} (ha : 0<a) (n : Label) (x : Space) :
    phase a n ((a/3) • x) = phase 3 n x := by
  unfold phase
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
  have h : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring

theorem scaled_cell {a : ℝ} (ha : 0<a) (f : Space → ℂ) :
    (∫ x in Q 3, f ((a/3) • x)) = (((a/3)⁻¹)^3 : ℝ) • ∫ x in Q a, f x := by
  have h : 0<a/3 := by positivity
  have ha' : a = a/3*3 := by ring
  have hm (x : Space) : (a/3) • x ∈ Q a ↔ x ∈ Q 3 := by
    apply forall_congr'
    intro j
    change -a < a/3*x j ∧ a/3*x j < a ↔ -3 < x j ∧ x j < 3
    conv_lhs => lhs; lhs; rw [ha']
    conv_lhs => rhs; rhs; rw [ha']
    rw [←mul_neg, mul_lt_mul_left h, mul_lt_mul_left h]
  have hi (x : Space) : (Q a).indicator f ((a/3) • x) =
      (Q 3).indicator (fun x => f ((a/3) • x)) x := by
    classical
    by_cases hx : x ∈ Q 3
    · rw [indicator_of_mem ((hm x).mpr hx),indicator_of_mem hx]
    · rw [indicator_of_not_mem (mt (hm x).mp hx),indicator_of_not_mem hx]
  have H := MeasureTheory.Measure.integral_comp_smul_of_nonneg (volume : Measure Space)
    ((Q a).indicator f) (a/3) (hR := h.le)
  simpa only [hi,integral_indicator (measurableSet_Q _),Module.finrank_pi_fintype,
    Module.finrank_self,Finset.sum_const_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Nat.cast_ofNat,mul_one,inv_pow] using H

theorem coefficient_scaled {a : ℝ} (ha : 0<a) (f : Space → ℂ) (n : Label) :
    Input3SmoothPeriodicTests.coefficient (fun x => f ((a/3) • x)) n = coefficient a f n := by
  have h := scaled_cell ha (fun r => phase a n r * f r)
  simp_rw [phase_scaled ha] at h
  rw [Input3SmoothPeriodicTests.coefficient, h, coefficient, Complex.real_smul]
  push_cast
  have hz : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp
  ring

theorem scaled_periodic {a : ℝ} {f : Space → ℂ}
    (hp : ∀ x j, f (x + Pi.single j (2*a)) = f x) :
    ∀ x j, f ((a/3) • (x + Pi.single j (6:ℝ))) = f ((a/3) • x) := by
  intro x j
  rw [smul_add]
  have e : (a/3) • (Pi.single j (6:ℝ) : Space) = Pi.single j (2*a) := by
    ext l
    by_cases h : j=l
    · simp [Pi.smul_apply, Pi.single_apply,h]
      ring
    · simp [Pi.smul_apply, Pi.single_apply,h]
  rw [e,hp]

theorem cube_reconstruction {a : ℝ} (ha : 0<a) (f : Space → ℂ) (hc : Continuous f)
    (hp : ∀ x j, f (x + Pi.single j (2*a)) = f x)
    (hs : Summable (coefficient a f)) (r : Space) :
    HasSum (fun n => coefficient a f n * (starRingEnd ℂ) (phase a n r)) (f r) := by
  let b := a/3
  have hb : b≠0 := (div_pos ha (by norm_num)).ne'
  let x := b⁻¹ • r
  have hx : b • x = r := smul_inv_smul₀ hb r
  let g : Space → ℂ := fun z => f (b • z)
  have he : Input3SmoothPeriodicTests.coefficient g = coefficient a f :=
    funext (coefficient_scaled ha f)
  have H := Input3CubeTorus.cube_reconstruction g (hc.comp (continuous_const.smul continuous_id))
    (scaled_periodic hp) (he.symm ▸ hs) x
  have hphase (n : Label) : phase a n r = phase 3 n x := hx ▸ phase_scaled ha n x
  change HasSum _ (f (b • x)) at H
  rw [hx,he] at H
  simpa only [hphase] using H

/-- No summability or Fourier-series representation is assumed for uniqueness. -/
theorem coefficients_determine {a : ℝ} (ha : 0<a) {f g : Space → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ x j, f (x+Pi.single j (2*a)) = f x)
    (hq : ∀ x j, g (x+Pi.single j (2*a)) = g x)
    (he : ∀ n, coefficient a f n = coefficient a g n) : f = g := by
  let h : Space → ℂ := fun x => f x-g x
  have hz : coefficient a h = 0 := by
    ext n : 1
    have hi (w : Space → ℂ) (hw : Continuous w) :
        IntegrableOn (fun r => phase a n r * w r) (Q a) :=
      integrableOn_Q_of_continuous _ ((continuous_phase a n).mul hw)
    simp only [h,coefficient,mul_sub, integral_sub (hi f hf) (hi g hg),Pi.zero_apply]
    simpa only [coefficient,sub_eq_zero] using sub_eq_zero.mpr (he n)
  funext x
  have H := cube_reconstruction ha h (hf.sub hg) (fun r j => by simp [h,hp,hq])
    (hz ▸ summable_zero) x
  rw [hz] at H
  simp only [Pi.zero_apply,zero_mul] at H
  exact sub_eq_zero.mp (H.unique hasSum_zero)

end Input3AllPeriodSeparation
