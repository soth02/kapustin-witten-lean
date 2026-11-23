import Input2ExteriorNumerator

noncomputable section
namespace Input2ExteriorModes

noncomputable def minor2 (p : Fin 4 → Fin 4 → ℝ) : ℝ :=
  p 0 0 * p 1 1 - p 0 1 ^ 2

private noncomputable def polynomial (x k : ℝ) : ℝ :=
  -2*(x - 1)*(256*k^4*x^2 - 1024*k^3*x^3 - 512*k^3*x^2 + 768*k^2*x^4 + 1824*k^2*x^3 - 416*k^2*x^2 + 1152*k^2*x - 1856*k*x^4 + 1568*k*x^3 - 1632*k*x^2 - 1152*k*x + 512*x^5 - 975*x^4 + 998*x^3 + 705*x^2 - 1512*x + 1296)

private theorem value (x k : ℝ) : minor2 (numerator x k) = polynomial x k := by
  simp only [minor2, numerator, polynomial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private noncomputable def posCoeff0 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(2592*(1-x)^4 + 14544*x*(1-x)^3 + 23810*x^2*(1-x)^2 + 16562*x^3*(1-x) + 3680*x^4)

private theorem posCoeff0_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff0 x := by
  unfold posCoeff0
  positivity

private noncomputable def posCoeff1 (x : ℝ) : ℝ :=
  (x)*((1 - x)^2)*(6912*(1-x)^2 + 18240*x*(1-x) + 8896*x^2)

private theorem posCoeff1_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff1 x := by
  unfold posCoeff1
  positivity

private noncomputable def posCoeff2 (x : ℝ) : ℝ :=
  (1 - x)*(x)*(2304*(1-x)^3 + 12224*x*(1-x)^2 + 8896*x^2*(1-x) + 512*x^3)

private theorem posCoeff2_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff2 x := by
  unfold posCoeff2
  positivity

private noncomputable def posCoeff3 (x : ℝ) : ℝ :=
  (1 - x)*(x^2)*(3072*(1-x) + 1024*x)

private theorem posCoeff3_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff3 x := by
  unfold posCoeff3
  positivity

private noncomputable def posCoeff4 (x : ℝ) : ℝ :=
  (1 - x)*(x^2)*(512)

private theorem posCoeff4_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff4 x := by
  unfold posCoeff4
  positivity

private theorem pos_identity (x t : ℝ) : polynomial x (t + 2) =
    posCoeff0 x + posCoeff1 x*t^1 + posCoeff2 x*t^2 + posCoeff3 x*t^3 + posCoeff4 x*t^4 := by
  unfold polynomial posCoeff0 posCoeff1 posCoeff2 posCoeff3 posCoeff4
  ring

private theorem pos_positive (x t : ℝ) (hx : 0 < x) (hy : 0 < 1-x) (ht : 0 ≤ t) :
    0 < polynomial x (t + 2) := by
  rw [pos_identity]
  have hc0 := posCoeff0_pos x hx hy
  have hc1 := posCoeff1_pos x hx hy
  have hc2 := posCoeff2_pos x hx hy
  have hc3 := posCoeff3_pos x hx hy
  have hc4 := posCoeff4_pos x hx hy
  positivity

private noncomputable def negCoeff0 (x : ℝ) : ℝ :=
  (1 - x)*(2592*(1-x)^5 + 14544*x*(1-x)^4 + 37634*x^2*(1-x)^3 + 56114*x^3*(1-x)^2 + 47840*x^4*(1-x) + 18432*x^5)

private theorem negCoeff0_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff0 x := by
  unfold negCoeff0
  positivity

private noncomputable def negCoeff1 (x : ℝ) : ℝ :=
  (1 - x)*(x)*(6912*(1-x)^3 + 27456*x*(1-x)^2 + 44480*x^2*(1-x) + 30720*x^3)

private theorem negCoeff1_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff1 x := by
  unfold negCoeff1
  positivity

private noncomputable def negCoeff2 (x : ℝ) : ℝ :=
  (1 - x)*(x)*(2304*(1-x)^3 + 12224*x*(1-x)^2 + 27328*x^2*(1-x) + 18944*x^3)

private theorem negCoeff2_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff2 x := by
  unfold negCoeff2
  positivity

private noncomputable def negCoeff3 (x : ℝ) : ℝ :=
  (1 - x)*(x^2)*(3072*(1-x) + 5120*x)

private theorem negCoeff3_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff3 x := by
  unfold negCoeff3
  positivity

private noncomputable def negCoeff4 (x : ℝ) : ℝ :=
  (1 - x)*(x^2)*(512)

private theorem negCoeff4_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff4 x := by
  unfold negCoeff4
  positivity

private theorem neg_identity (x t : ℝ) : polynomial x (-t - 1) =
    negCoeff0 x + negCoeff1 x*t^1 + negCoeff2 x*t^2 + negCoeff3 x*t^3 + negCoeff4 x*t^4 := by
  unfold polynomial negCoeff0 negCoeff1 negCoeff2 negCoeff3 negCoeff4
  ring

private theorem neg_positive (x t : ℝ) (hx : 0 < x) (hy : 0 < 1-x) (ht : 0 ≤ t) :
    0 < polynomial x (-t - 1) := by
  rw [neg_identity]
  have hc0 := negCoeff0_pos x hx hy
  have hc1 := negCoeff1_pos x hx hy
  have hc2 := negCoeff2_pos x hx hy
  have hc3 := negCoeff3_pos x hx hy
  have hc4 := negCoeff4_pos x hx hy
  positivity

theorem exterior_minor2 (x k : ℝ) (hx : 0 < x) (hy : x < 1)
    (hk : k ≤ -1 ∨ 2 ≤ k) : 0 < minor2 (numerator x k) := by
  rw [value]
  rcases hk with hn | hp
  · simpa only [show -(-1-k)-1 = k by ring] using neg_positive x (-1-k) hx (sub_pos.mpr hy) (by linarith)
  · simpa only [show (k-2)+2 = k by ring] using pos_positive x (k-2) hx (sub_pos.mpr hy) (by linarith)

end Input2ExteriorModes
