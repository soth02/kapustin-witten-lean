import Input2BandCoordinates
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Input2ConeComparison

def sixLift (u : ℝ → Two) (x : ℝ → Four) : ℝ → CValue := (twoEmbed ∘ u) + (fourEmbed ∘ x)

theorem six_test {u : ℝ → Two} {x : ℝ → Four} (hu : BandTest u) (hx : BandTest x) :
    BandTest (sixLift u x) := test_add (test_two hu) (test_four hx)

theorem six_meridian (m : ℤ) {u : ℝ → Two} {x : ℝ → Four} (hu : BandTest u) (hx : BandTest x)
    {b : ℝ} (hb : b ∈ band) : meridian generator m (sixLift u x) b =
    sixFrame (twoAction (-m) u b) (fourAction (-m) x b) := by
  rw [sixLift,meridian_add m ((test_two hu).1.differentiable (by simp) b)
    ((test_four hx).1.differentiable (by simp) b),
    physical_jet (hu.1.differentiable (by simp)) m b hb,physical_four_jet (hx.1.differentiable (by simp) b) m hb]
  rfl

theorem six_gap (m : ℤ) (h : FourGap (-m)) {u : ℝ → Two} {x : ℝ → Four}
    (hu : BandTest u) (hx : BandTest x) : Gap m (sixLift u x) := by
  apply gap_add m (test_two hu) (test_four hx)
  · intro b _
    exact cross_two_four (u b) (x b)
  · intro b hb
    rw [physical_jet (hu.1.differentiable (by simp)) m b hb,physical_four_jet (hx.1.differentiable (by simp) b) m hb]
    apply cross_two_four
  · have hunit := physical_two_gap m u hu.1 hu.2
    have hmass : 0 ≤ ∫ b in band, ‖twoEmbed (u b)‖^2 := integral_nonneg (fun _ => sq_nonneg _)
    change (9/16:ℝ)*(∫ b in band, ‖twoEmbed (u b)‖^2) ≤ _
    linarith
  · exact physical_four_gap m h x hx.1 hx.2

theorem star_gap (m : ℤ) {u : ℝ → CValue} (hu : BandTest u) (h : Gap (-m) u) :
    Gap m (starFibre ∘ u) := by
  have e (b : ℝ) := star_meridian m u b (hu.1.differentiable (by simp) b)
  unfold Gap
  simpa only [Function.comp_apply,e,star_norm] using h

def halfLift (u : ℝ → Two) (x : ℝ → Four) (v : ℝ → Two) (y : ℝ → Four) : ℝ → CValue :=
  sixLift u x + starFibre ∘ sixLift v y

theorem half_test {u v : ℝ → Two} {x y : ℝ → Four}
    (hu : BandTest u) (hx : BandTest x) (hv : BandTest v) (hy : BandTest y) :
    BandTest (halfLift u x v y) := test_add (six_test hu hx) (test_star (six_test hv hy))

theorem half_meridian (m : ℤ) {u v : ℝ → Two} {x y : ℝ → Four}
    (hu : BandTest u) (hx : BandTest x) (hv : BandTest v) (hy : BandTest y) {b : ℝ} (hb : b ∈ band) :
    meridian generator m (halfLift u x v y) b =
    halfFrame (twoAction (-m) u b) (fourAction (-m) x b) (twoAction m v b) (fourAction m y b) := by
  rw [halfLift,meridian_add m ((six_test hu hx).1.differentiable (by simp) b)
    ((test_star (six_test hv hy)).1.differentiable (by simp) b),six_meridian _ hu hx hb,
    star_meridian _ _ _ ((six_test hv hy).1.differentiable (by simp) b),six_meridian _ hv hy hb,neg_neg]
  rfl

theorem half_gap (m : ℤ) (hn : FourGap (-m)) (hp : FourGap m)
    {u v : ℝ → Two} {x y : ℝ → Four}
    (hu : BandTest u) (hx : BandTest x) (hv : BandTest v) (hy : BandTest y) :
    Gap m (halfLift u x v y) := by
  apply gap_add m (six_test hu hx) (test_star (six_test hv hy))
  · intro b _
    exact six_star_orthogonal _ _ _ _
  · intro b hb
    rw [six_meridian _ hu hx hb,star_meridian m _ b ((six_test hv hy).1.differentiable (by simp) b),
      six_meridian _ hv hy hb]
    exact six_star_orthogonal _ _ _ _
  · exact six_gap m hn hu hx
  · apply star_gap m (six_test hv hy)
    exact six_gap (-m) (by simpa using hp) hv hy

end Input2ConeComparison
#print axioms Input2ConeComparison.half_gap
