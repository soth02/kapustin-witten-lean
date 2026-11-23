import Input2ExteriorNumerator

noncomputable section
namespace Input2ExteriorModes

noncomputable def minor1 (p : Fin 4 → Fin 4 → ℝ) : ℝ :=
  p 0 0

private noncomputable def polynomial (x k : ℝ) : ℝ :=
  -2*(-16*k^2*x + 48*k*x^2 + 16*k*x - 17*x^2 - 11*x - 36)

private theorem value (x k : ℝ) : minor1 (numerator x k) = polynomial x k := by rfl

private noncomputable def posCoeff0 (x : ℝ) : ℝ :=
  (1 - x)*(72*(1-x) + 230*x)

private theorem posCoeff0_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff0 x := by
  unfold posCoeff0
  positivity

private noncomputable def posCoeff1 (x : ℝ) : ℝ :=
  (1 - x)*(x)*(96)

private theorem posCoeff1_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff1 x := by
  unfold posCoeff1
  positivity

private noncomputable def posCoeff2 (x : ℝ) : ℝ :=
  (x)*(32)

private theorem posCoeff2_pos (x : ℝ) (hx : 0 < x) (_hy : 0 < 1-x) :
    0 < posCoeff2 x := by
  unfold posCoeff2
  positivity

private theorem pos_identity (x t : ℝ) : polynomial x (t + 2) =
    posCoeff0 x + posCoeff1 x*t^1 + posCoeff2 x*t^2 := by
  unfold polynomial posCoeff0 posCoeff1 posCoeff2
  ring

private theorem pos_positive (x t : ℝ) (hx : 0 < x) (hy : 0 < 1-x) (ht : 0 ≤ t) :
    0 < polynomial x (t + 2) := by
  rw [pos_identity]
  have hc0 := posCoeff0_pos x hx hy
  have hc1 := posCoeff1_pos x hx hy
  have hc2 := posCoeff2_pos x hx hy
  positivity

private noncomputable def negCoeff0 (x : ℝ) : ℝ :=
  (72*(1-x)^2 + 230*x*(1-x) + 288*x^2)

private theorem negCoeff0_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff0 x := by
  unfold negCoeff0
  positivity

private noncomputable def negCoeff1 (x : ℝ) : ℝ :=
  (x)*(96*(1-x) + 192*x)

private theorem negCoeff1_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff1 x := by
  unfold negCoeff1
  positivity

private noncomputable def negCoeff2 (x : ℝ) : ℝ :=
  (x)*(32)

private theorem negCoeff2_pos (x : ℝ) (hx : 0 < x) (_hy : 0 < 1-x) :
    0 < negCoeff2 x := by
  unfold negCoeff2
  positivity

private theorem neg_identity (x t : ℝ) : polynomial x (-t - 1) =
    negCoeff0 x + negCoeff1 x*t^1 + negCoeff2 x*t^2 := by
  unfold polynomial negCoeff0 negCoeff1 negCoeff2
  ring

private theorem neg_positive (x t : ℝ) (hx : 0 < x) (hy : 0 < 1-x) (ht : 0 ≤ t) :
    0 < polynomial x (-t - 1) := by
  rw [neg_identity]
  have hc0 := negCoeff0_pos x hx hy
  have hc1 := negCoeff1_pos x hx hy
  have hc2 := negCoeff2_pos x hx hy
  positivity

theorem exterior_minor1 (x k : ℝ) (hx : 0 < x) (hy : x < 1)
    (hk : k ≤ -1 ∨ 2 ≤ k) : 0 < minor1 (numerator x k) := by
  rw [value]
  rcases hk with hn | hp
  · simpa only [show -(-1-k)-1 = k by ring] using neg_positive x (-1-k) hx (sub_pos.mpr hy) (by linarith)
  · simpa only [show (k-2)+2 = k by ring] using pos_positive x (k-2) hx (sub_pos.mpr hy) (by linarith)

end Input2ExteriorModes
