import CPhysLiteralSignedPotentialQuadratic223
import CPhysHighTailModeDifference122
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysActualHighTailPotentialComparison223

theorem literal_high_tail_potential_comparison
    (n : ℤ) (hn : 4 ≤ n) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (u : C24) :
    let Z : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m v =>
      CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.R v) +
        (Complex.I * (m : ℂ)) • CPhysOutputHermitianSymmetries134.lift
          (CPhysOutputHermitianSymmetries134.B v);
    let K : ℤ → ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun m v =>
      (s v : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Z m v);
    let Kp : ℤ → Matrix (Fin 24) (Fin 24) ℂ := fun m i j =>
      deriv (fun v : ℝ => K m v i j) h;
    let Pdir : ℤ → ℝ := fun m =>
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (u i) * (((Z m h).conjTranspose * Z m h - Kp m) i j) * u j).re;
    let ang : ℤ → C24 := fun m k =>
      Complex.I * (m : ℂ) * u k + mv G u k;
    Pdir 4 - (1 / 16 : ℝ) * square (ang 4) / p h +
      ((n : ℝ) - 4) * ((7 / 2 : ℝ) * square u) / p h ≤
      Pdir n - (1 / 16 : ℝ) * square (ang n) / p h := by
  intro Z K Kp Pdir ang
  dsimp only [Pdir, ang]
  rw [CPhysLiteralSignedPotentialQuadratic223.literal_signed_potential_quadratic
        (4 : Int) h hh0 hh1 u,
      CPhysLiteralSignedPotentialQuadratic223.literal_signed_potential_quadratic
        n h hh0 hh1 u]
  have hp : 0 < p h := by
    dsimp [p]
    nlinarith
  have hd := div_le_div_of_nonneg_right
    (CPhysHighTailModeDifference122.tail_mode_monotone n hn h hh0 hh1 u) hp.le
  simp only [add_div, sub_div] at hd
  linarith

end CPhysActualHighTailPotentialComparison223
