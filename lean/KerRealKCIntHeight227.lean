import KerRealKCIntActualDisk227
import KerRealKCIntOffField227
import KerRealKCIntCover226

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealKCIntHeight227
open MeasureTheory
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWTargetApproximation
open scoped ENNReal ContDiff

theorem kci_height227 (η : ℝ → ℝ) (L : ℝ)
    (hη : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    (h1 : ∀ t : ℝ, t ≤ 1 / 2 → η t = 1)
    (h0 : ∀ t : ℝ, 1 ≤ t → η t = 0)
    (hrange : ∀ t : ℝ, 0 ≤ η t ∧ η t ≤ 1)
    (hd0 : ∀ t : ℝ, (t ≤ 1 / 2 ∨ 1 ≤ t) → deriv η t = 0)
    (hL : ∀ t : ℝ, |deriv η t| ≤ L)
    (d : Data) (ha : 0 < d.a) (M : ℝ) (weight : SpatialPoint → ℝ)
    (hW : WeightBound d.a M weight) (hwc : ContinuousOn weight spatialH)
    (b c m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (hoff : ∀ z ∈ spatialH, (polyP d z) ^ 2 + (polyQ z) ^ 2 ≠ 0 →
      m z = muQuotient d b z)
    (hhor : ∀ z ∈ spatialH,
      pairDerivative m 1 z 0 - pairDerivative m 0 z 1 = (weight z)⁻¹ * c z 0 ∧
      pairDerivative m 0 z 0 + pairDerivative m 1 z 1 = (weight z)⁻¹ * c z 1)
    (y : ℝ) (hy : 0 < y) :
    (∫⁻ ζ : ℂ, ENNReal.ofReal (‖weight ![ζ.re, ζ.im, y] • m ![ζ.re, ζ.im, y]‖ ^ 2 / y ^ 4)) ≤
      ENNReal.ofReal (1600 * (Real.exp (2 * M) * 202) ^ 4) *
          (∫⁻ ζ : ℂ, ENNReal.ofReal (‖heightDivide 1 c ![ζ.re, ζ.im, y]‖ ^ 2)) +
        ENNReal.ofReal (128 * (Real.exp (2 * M) * 202) ^ 4 * L ^ 2 * Real.exp (2 * M) +
            2 * Real.exp (2 * M)) *
          (∫⁻ ζ : ℂ, ENNReal.ofReal (‖heightDivide 1 b ![ζ.re, ζ.im, y]‖ ^ 2)) := by
  let f : ℂ → ℝ≥0∞ := fun ζ => ENNReal.ofReal
    (‖weight ![ζ.re, ζ.im, y] • m ![ζ.re, ζ.im, y]‖ ^ 2 / y ^ 4)
  let B : ℂ → ℝ≥0∞ := fun ζ => ENNReal.ofReal (‖heightDivide 1 b ![ζ.re, ζ.im, y]‖ ^ 2)
  let C : ℂ → ℝ≥0∞ := fun ζ => ENNReal.ofReal (‖heightDivide 1 c ![ζ.re, ζ.im, y]‖ ^ 2)
  let E := Real.exp (2*M)
  let G := (E*202)^4
  let A := ENNReal.ofReal (800*G)
  let D := ENNReal.ofReal (32*G*L^2)
  let T := ENNReal.ofReal (2*E)
  let IB := ∫⁻ ζ, B ζ
  let IC := ∫⁻ ζ, C ζ
  have off (ζ : ℂ) (hp : y^2 ≤ (ζ.re-d.a)^2+ζ.im^2)
      (hn : y^2 ≤ (ζ.re+d.a)^2+ζ.im^2) : f ζ ≤ T * B ζ := by
    have h := KerRealKCIntOffField227.kci_off_field227 d M weight hW b m hoff
      ![ζ.re, ζ.im, y] (KerRealConjCutoffDbar217.mem_spatialH_triple _ _ _ hy)
      (by simpa using hp) (by simpa using hn)
    dsimp [f, T, B, E]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.exp (2*M))]
    exact ENNReal.ofReal_le_ofReal h
  have region (S : Set ℂ) (hS : MeasurableSet S)
      (hs : ∀ ζ ∈ S, y^2 ≤ (ζ.re-d.a)^2+ζ.im^2 ∧ y^2 ≤ (ζ.re+d.a)^2+ζ.im^2) :
      (∫⁻ ζ in S, f ζ) ≤ T * IB := by
    calc
      _ ≤ ∫⁻ ζ in S, T * B ζ := setLIntegral_mono' hS (fun ζ hζ => off ζ (hs ζ hζ).1 (hs ζ hζ).2)
      _ = T * (∫⁻ ζ in S, B ζ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ T * IB := mul_le_mul_left' (setLIntegral_le_lintegral S B) T
  have disk (a0 ρ : ℝ) (hρ : 0 < ρ) (hρy : ρ ≤ 5*y)
      (hs : ∀ ζ ∈ Metric.ball (a0 : ℂ) ρ \ Metric.ball (a0 : ℂ) (ρ/2),
        y^2 ≤ (ζ.re-d.a)^2+ζ.im^2 ∧ y^2 ≤ (ζ.re+d.a)^2+ζ.im^2) :
      (∫⁻ ζ in Metric.ball (a0 : ℂ) (ρ/2), f ζ) ≤ A*IC + D*(T*IB) := by
    have h := KerRealKCIntActualDisk227.kci_actual_disk227 η L hη h1 h0 hrange hd0 hL
      d M weight hW c m hm hhor a0 ρ y hy hρ hρy
    exact h.trans (add_le_add
      (mul_le_mul_left' (setLIntegral_le_lintegral (Metric.ball (a0 : ℂ) ρ) C) A)
      (mul_le_mul_left' (region _ (measurableSet_ball.diff measurableSet_ball) hs) D))
  have highOff (ζ : ℂ) (hζ : d.a+y ≤ ‖ζ‖) :
      y^2 ≤ (ζ.re-d.a)^2+ζ.im^2 ∧ y^2 ≤ (ζ.re+d.a)^2+ζ.im^2 := by
    simpa only [one_mul, one_pow] using
      (KerRealKCIntCover226.kci_cover226 d.a 1 y ha (by norm_num) hy ζ).2.2.1 (by simpa using hζ)
  have bound : (∫⁻ ζ, f ζ) ≤ (A*IC+D*(T*IB)) + (A*IC+D*(T*IB)) + T*IB := by
    rcases le_or_lt (3*y) (2*d.a) with hlo | hhi
    · have lowDisk (s : ℝ) (hs : s=1 ∨ s= -1) :
          (∫⁻ ζ in Metric.ball ((s*d.a : ℝ) : ℂ) y, f ζ) ≤ A*IC+D*(T*IB) := by
        have h := disk (s*d.a) (2*y) (by linarith) (by linarith) (by
          intro ζ hζ
          have hb : y ≤ ‖ζ-((s*d.a : ℝ) : ℂ)‖ ∧ ‖ζ-((s*d.a : ℝ) : ℂ)‖ < 2*y := by
            simpa only [Set.mem_diff, Metric.mem_ball, dist_eq_norm, not_lt,
              show 2*y/2=y by ring] using And.intro hζ.2 hζ.1
          simpa only [one_mul, one_pow] using
            (KerRealKCIntCover226.kci_cover226 d.a 1 y ha (by norm_num) hy ζ).1
              (by simpa using hlo) s hs (by simpa using hb.1) (by simpa using hb.2))
        simpa only [show 2*y/2=y by ring] using h
      let U := Metric.ball (d.a : ℂ) y ∪ Metric.ball ((-d.a : ℝ) : ℂ) y
      have hu : (∫⁻ ζ in U, f ζ) ≤ (A*IC+D*(T*IB))+(A*IC+D*(T*IB)) :=
        (lintegral_union_le f _ _).trans (add_le_add
          (by simpa using lowDisk 1 (Or.inl rfl)) (by simpa using lowDisk (-1) (Or.inr rfl)))
      have he : (∫⁻ ζ in Uᶜ, f ζ) ≤ T*IB := region _
        ((measurableSet_ball.union measurableSet_ball).compl) (by
          intro ζ hζ
          have hn : y ≤ ‖ζ-(d.a : ℂ)‖ ∧ y ≤ ‖ζ-((-d.a : ℝ) : ℂ)‖ := by
            simpa only [U, Set.mem_compl_iff, Set.mem_union, Metric.mem_ball, dist_eq_norm,
              not_or, not_lt] using hζ
          have hp := KerRealKCIntCover226.norm_sub_ofReal_sq ζ d.a
          have hm' := KerRealKCIntCover226.norm_sub_ofReal_sq ζ (-d.a)
          constructor <;> nlinarith [sq_nonneg (‖ζ-(d.a : ℂ)‖-y),
            sq_nonneg (‖ζ-((-d.a : ℝ) : ℂ)‖-y)])
      rw [← lintegral_add_compl f (measurableSet_ball.union measurableSet_ball)]
      exact add_le_add hu he
    · have hd := disk 0 (2*(d.a+y)) (by linarith) (by linarith) (by
        intro ζ hζ
        apply highOff ζ
        have hn : d.a+y ≤ ‖ζ‖ := by
          simpa only [Metric.mem_ball, Complex.ofReal_zero, dist_zero_right,
            show 2*(d.a+y)/2=d.a+y by ring, not_lt] using hζ.2
        exact hn)
      have he : (∫⁻ ζ in (Metric.ball (0 : ℂ) (d.a+y))ᶜ, f ζ) ≤ T*IB :=
        region _ measurableSet_ball.compl (by
          intro ζ hζ
          apply highOff ζ
          simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hζ)
      have hd' : (∫⁻ ζ in Metric.ball (0 : ℂ) (d.a+y), f ζ) ≤ A*IC+D*(T*IB) := by
        simpa only [Complex.ofReal_zero, show 2*(d.a+y)/2=d.a+y by ring] using hd
      rw [← lintegral_add_compl f measurableSet_ball]
      exact (add_le_add hd' he).trans (add_le_add_right (le_add_right le_rfl) _)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have algebra : (A*IC+D*(T*IB))+(A*IC+D*(T*IB))+T*IB =
      ENNReal.ofReal (1600*G)*IC + ENNReal.ofReal (128*G*L^2*E+2*E)*IB := by
    dsimp [A, D, T]
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ 128*G*L^2*E) (by positivity : 0 ≤ 2*E)]
    have hA : ENNReal.ofReal (1600*G) = ENNReal.ofReal (800*G)+ENNReal.ofReal (800*G) := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 800*G) (by positivity : 0 ≤ 800*G)]; congr 1; ring
    have hD : ENNReal.ofReal (128*G*L^2*E) =
        ENNReal.ofReal (32*G*L^2)*ENNReal.ofReal (2*E)+
        ENNReal.ofReal (32*G*L^2)*ENNReal.ofReal (2*E) := by
      rw [← mul_add, ← ENNReal.ofReal_add (by positivity : 0 ≤ 2*E) (by positivity : 0 ≤ 2*E),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32*G*L^2)]
      congr 1; ring
    rw [hA, hD]
    ring
  exact bound.trans_eq algebra


end KerRealKCIntHeight227
