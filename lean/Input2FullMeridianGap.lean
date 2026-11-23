import Input2HalfAngularGap
set_option autoImplicit false
noncomputable section
open KWSzaHtail258 Input2ActualRadialClifford268 MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology
namespace Input2ConeComparison

def upperLift (w : ℝ → CValue) :=
  halfLift (readTwo ∘ w) (readFour ∘ w) (readTwo ∘ starFibre ∘ w) (readFour ∘ starFibre ∘ w)

theorem upper_eq (w : ℝ → CValue) (b : ℝ) : upperLift w b = selectUpper (w b) := decode_half _

theorem upper_test {w : ℝ → CValue} (hw : BandTest w) : BandTest (upperLift w) :=
  half_test (test_readTwo hw) (test_readFour hw) (test_readTwo (test_star hw)) (test_readFour (test_star hw))

theorem upper_values (w : ℝ → CValue) (b : ℝ) : UpperRows (rows (upperLift w b)) := half_upper _ _ _ _

theorem upper_action (m : ℤ) {w : ℝ → CValue} (hw : BandTest w) {b : ℝ} (hb : b ∈ band) :
    UpperRows (rows (meridian generator m (upperLift w) b)) := by
  rw [upperLift,half_meridian m (test_readTwo hw) (test_readFour hw) (test_readTwo (test_star hw))
    (test_readFour (test_star hw)) hb]
  apply half_upper

theorem upper_gap (m : ℤ) (hn : FourGap (-m)) (hp : FourGap m) {w : ℝ → CValue} (hw : BandTest w) :
    Gap m (upperLift w) :=
  half_gap m hn hp (test_readTwo hw) (test_readFour hw) (test_readTwo (test_star hw)) (test_readFour (test_star hw))

theorem moving_gap (m : ℤ) {u : ℝ → CValue} (hu : BandTest u) (h : Gap m u) :
    Gap m (movingGamma u) := by
  have e (f : ℝ → CValue) : (∫ b in band, ‖movingGamma f b‖^2) = ∫ b in band, ‖f b‖^2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro b hb
    exact moving_norm f b hb
  have eA : (∫ b in band, ‖meridian generator m (movingGamma u) b‖^2) =
      ∫ b in band, ‖movingGamma (meridian generator m u) b‖^2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro b hb
    simp only [gamma_meridian m u b hb (hu.1.differentiable (by simp) b),norm_neg]
  unfold Gap
  rw [e,eA,e]
  exact h

theorem gap_congr (m : ℤ) {f g : ℝ → CValue} (h : Set.EqOn f g band) (hf : Gap m f) : Gap m g := by
  have hv : (∫ b in band, ‖f b‖^2) = ∫ b in band, ‖g b‖^2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro b hb
    simp only [h hb]
  have ha : (∫ b in band, ‖meridian generator m f b‖^2) = ∫ b in band, ‖meridian generator m g b‖^2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro b hb
    have he : f =ᶠ[𝓝 b] g := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hb) (fun t ht => h ht)
    simp only [meridian,he.deriv_eq,h hb]
  unfold Gap at *
  rwa [←hv,←ha]

/-- For a fixed physical circle type, the only needed B4 estimates are at that type
and its negative. The angular measure on the band is the original height measure db. -/
theorem meridian_gap_at (m : ℤ) (hn : FourGap (-m)) (hp : FourGap m)
    (w : ℝ → CValue) (hw : BandTest w) : Gap m w := by
  let u := upperLift w
  let t := -movingGamma w
  let v := upperLift t
  have hu : BandTest u := upper_test hw
  have ht : BandTest t := test_neg (test_gamma hw)
  have hv : BandTest v := upper_test ht
  have hi (b : ℝ) (z z' : CValue) (h : UpperRows (rows z)) (h' : UpperRows (rows z')) :
      ⟪z,radialGamma ![rho b,0,b] z'⟫_ℂ = 0 := by
    have e : radialGamma ![rho b,0,b] z' = pack (gammaRows (rho b) b (rows z')) :=
      raw_gamma (rho b) b (rows z')
    rw [e]
    exact upper_gamma_orthogonal (rho b) b (rows z) (rows z') h h'
  have hg : Gap m (u + movingGamma v) := by
    apply gap_add m hu (test_gamma hv)
    · intro b _
      exact hi b _ _ (upper_values w b) (upper_values t b)
    · intro b hb
      rw [gamma_meridian m v b hb (hv.1.differentiable (by simp) b),inner_neg_right]
      exact neg_eq_zero.mpr (hi b _ _ (upper_action m hw hb) (upper_action m ht hb))
    · exact upper_gap m hn hp hw
    · exact moving_gap m hv (upper_gap m hn hp ht)
  refine gap_congr m ?_ hg
  intro b hb
  change upperLift w b + radialGamma ![rho b,0,b] (upperLift t b) = w b
  rw [upper_eq,upper_eq]
  have hs : (rho b:ℂ)^2 = 1-(b:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-b^2 by nlinarith [hb.1,hb.2])
  exact upper_complement (rho b) b hs (w b)

theorem all_meridian_gap (hg : ∀ k : ℤ, FourGap k) (m : ℤ) (w : ℝ → CValue)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Set.Ioo 0 1) : Gap m w :=
  meridian_gap_at m (hg (-m)) (hg m) w ⟨hw,hs⟩

theorem large_meridian_gap (m : ℤ) (hm : m ≤ -2 ∨ 2 ≤ m) (w : ℝ → CValue)
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ Set.Ioo 0 1) : Gap m w :=
  meridian_gap_at m (four_exterior_gap _ (by omega)) (four_exterior_gap _ (by omega)) w ⟨hw,hs⟩

end Input2ConeComparison
#print axioms Input2ConeComparison.all_meridian_gap
#print axioms Input2ConeComparison.large_meridian_gap
