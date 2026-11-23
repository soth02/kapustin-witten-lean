import Input2InverseMassComparison518
import Input2InverseMassBound518
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped ENNReal
namespace Input2Scalarassembly1514
theorem mass_of_two_comparisons
    (b p : ℝ) (hb : 0 < b) (hp : 1 ≤ p)
    (e h q : ℝ → ℝ) (G : Set ℝ)
    (hG : volume (Set.Ioo 0 b \ G) = 0) (hbG : b ∈ G)
    (he0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ e R)
    (heint : IntegrableOn e (Set.Ioo 0 b))
    (hh0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ h R)
    (hhint : IntegrableOn h (Set.Ioo 0 b))
    (hqe : ∀ R ∈ G, -e R ≤ q R)
    (hqe_upper : ∀ R ∈ G, q R ≤ e R)
    (hWp : ∀ a ∈ G, ∀ c ∈ G, 0 < a → a < c → c ≤ b →
      c ^ p * q c - a ^ p * q a ≤ ∫ R in a..c, R ^ p * h R)
    (hW1 : ∀ a ∈ G, ∀ c ∈ G, 0 < a → a < c → c ≤ b →
      q c + p * ∫ R in a..c, e R / R ≤ q a + ∫ R in a..c, h R) :
    ∫⁻ R in Set.Ioo 0 b, ENNReal.ofReal (e R / R) < ⊤ := by
  have hNB := Input2InverseMassComparison518.no_blowup_of_weighted_comparison
    b p hb hp e h q G hG heint hh0 hhint hqe_upper hWp
  exact Input2InverseMassBound518.inverse_mass_of_comparison
    b p hb (by linarith) e h q G hG hbG he0 heint hh0 hhint hqe hNB hW1
end Input2Scalarassembly1514
