import Input2ExteriorNumerator

noncomputable section
namespace Input2ExteriorModes

noncomputable def minor3 (p : Fin 4 → Fin 4 → ℝ) : ℝ :=
  p 0 0 * (p 1 1 * p 2 2 - p 1 2 ^ 2) - p 0 1 * (p 0 1 * p 2 2 - p 1 2 * p 0 2) +
      p 0 2 * (p 0 1 * p 1 2 - p 1 1 * p 0 2)

private noncomputable def polynomial (x k : ℝ) : ℝ :=
  4*x*(x - 1)^2*(4096*k^6*x^3 - 20480*k^5*x^4 - 12288*k^5*x^3 + 32768*k^4*x^5 + 58112*k^4*x^4 - 20224*k^4*x^3 + 35840*k^4*x^2 - 16384*k^3*x^6 - 109056*k^3*x^5 + 72704*k^3*x^4 - 55808*k^3*x^3 - 71680*k^3*x^2 + 67584*k^2*x^6 - 28880*k^2*x^5 - 61408*k^2*x^4 + 235824*k^2*x^3 - 144256*k^2*x^2 + 99072*k^2*x + 32768*k*x^7 - 87888*k*x^6 + 161008*k*x^5 - 306032*k*x^4 + 196176*k*x^3 + 21120*k*x^2 - 99072*k*x - 79215*x^6 + 185313*x^5 - 140857*x^4 - 39909*x^3 + 243548*x^2 - 240624*x + 88128)

private theorem value (x k : ℝ) : minor3 (numerator x k) = polynomial x k := by
  simp only [minor3, numerator, polynomial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private noncomputable def posCoeff0 (x : ℝ) : ℝ :=
  (x)*((1 - x)^3)*(352512*(1-x)^6 + 2297664*x*(1-x)^5 + 5218288*x^2*(1-x)^4 + 5542876*x^3*(1-x)^3 + 3034028*x^4*(1-x)^2 + 1140096*x^5*(1-x) + 113664*x^6)

private theorem posCoeff0_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff0 x := by
  unfold posCoeff0
  positivity

private noncomputable def posCoeff1 (x : ℝ) : ℝ :=
  (x^2)*((1 - x)^3)*(1188864*(1-x)^5 + 6056448*x*(1-x)^4 + 10953280*x^2*(1-x)^3 + 9193792*x^3*(1-x)^2 + 3734784*x^4*(1-x) + 495616*x^5)

private theorem posCoeff1_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff1 x := by
  unfold posCoeff1
  positivity

private noncomputable def posCoeff2 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^2)*(396288*(1-x)^5 + 3124736*x*(1-x)^4 + 6198464*x^2*(1-x)^3 + 4334272*x^3*(1-x)^2 + 1003520*x^4*(1-x) + 16384*x^5)

private theorem posCoeff2_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff2 x := by
  unfold posCoeff2
  positivity

private noncomputable def posCoeff3 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^3)*(860160*(1-x)^4 + 3225600*x*(1-x)^3 + 3389440*x^2*(1-x)^2 + 1155072*x^3*(1-x) + 65536*x^4)

private theorem posCoeff3_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff3 x := by
  unfold posCoeff3
  positivity

private noncomputable def posCoeff4 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^3)*(143360*(1-x)^3 + 840704*x*(1-x)^2 + 664576*x^2*(1-x) + 98304*x^3)

private theorem posCoeff4_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff4 x := by
  unfold posCoeff4
  positivity

private noncomputable def posCoeff5 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^4)*(147456*(1-x) + 65536*x)

private theorem posCoeff5_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff5 x := by
  unfold posCoeff5
  positivity

private noncomputable def posCoeff6 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^4)*(16384)

private theorem posCoeff6_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff6 x := by
  unfold posCoeff6
  positivity

private theorem pos_identity (x t : ℝ) : polynomial x (t + 2) =
    posCoeff0 x + posCoeff1 x*t^1 + posCoeff2 x*t^2 + posCoeff3 x*t^3 + posCoeff4 x*t^4 + posCoeff5 x*t^5 + posCoeff6 x*t^6 := by
  unfold polynomial posCoeff0 posCoeff1 posCoeff2 posCoeff3 posCoeff4 posCoeff5 posCoeff6
  ring

private theorem pos_positive (x t : ℝ) (hx : 0 < x) (hy : 0 < 1-x) (ht : 0 ≤ t) :
    0 < polynomial x (t + 2) := by
  rw [pos_identity]
  have hc0 := posCoeff0_pos x hx hy
  have hc1 := posCoeff1_pos x hx hy
  have hc2 := posCoeff2_pos x hx hy
  have hc3 := posCoeff3_pos x hx hy
  have hc4 := posCoeff4_pos x hx hy
  have hc5 := posCoeff5_pos x hx hy
  have hc6 := posCoeff6_pos x hx hy
  positivity

private noncomputable def negCoeff0 (x : ℝ) : ℝ :=
  (x)*((1 - x)^2)*(352512*(1-x)^7 + 2297664*x*(1-x)^6 + 7126000*x^2*(1-x)^5 + 13709788*x^3*(1-x)^4 + 17633132*x^4*(1-x)^3 + 15387456*x^5*(1-x)^2 + 8773632*x^6*(1-x) + 2359296*x^7)

private theorem negCoeff0_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff0 x := by
  unfold negCoeff0
  positivity

private noncomputable def negCoeff1 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^2)*(1188864*(1-x)^6 + 7328256*x*(1-x)^5 + 20600384*x^2*(1-x)^4 + 34096064*x^3*(1-x)^3 + 35093376*x^4*(1-x)^2 + 21880832*x^5*(1-x) + 6291456*x^6)

private theorem negCoeff1_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff1 x := by
  unfold negCoeff1
  positivity

private noncomputable def negCoeff2 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^2)*(396288*(1-x)^5 + 3124736*x*(1-x)^4 + 10400960*x^2*(1-x)^3 + 17513152*x^3*(1-x)^2 + 16320512*x^4*(1-x) + 6946816*x^5)

private theorem negCoeff2_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff2 x := by
  unfold negCoeff2
  positivity

private noncomputable def negCoeff3 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^3)*(860160*(1-x)^4 + 4159488*x*(1-x)^3 + 8775680*x^2*(1-x)^2 + 9474048*x^3*(1-x) + 4063232*x^4)

private theorem negCoeff3_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff3 x := by
  unfold negCoeff3
  positivity

private noncomputable def negCoeff4 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^3)*(143360*(1-x)^3 + 840704*x*(1-x)^2 + 1893376*x^2*(1-x) + 1327104*x^3)

private theorem negCoeff4_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff4 x := by
  unfold negCoeff4
  positivity

private noncomputable def negCoeff5 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^4)*(147456*(1-x) + 229376*x)

private theorem negCoeff5_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff5 x := by
  unfold negCoeff5
  positivity

private noncomputable def negCoeff6 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^4)*(16384)

private theorem negCoeff6_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff6 x := by
  unfold negCoeff6
  positivity

private theorem neg_identity (x t : ℝ) : polynomial x (-t - 1) =
    negCoeff0 x + negCoeff1 x*t^1 + negCoeff2 x*t^2 + negCoeff3 x*t^3 + negCoeff4 x*t^4 + negCoeff5 x*t^5 + negCoeff6 x*t^6 := by
  unfold polynomial negCoeff0 negCoeff1 negCoeff2 negCoeff3 negCoeff4 negCoeff5 negCoeff6
  ring

private theorem neg_positive (x t : ℝ) (hx : 0 < x) (hy : 0 < 1-x) (ht : 0 ≤ t) :
    0 < polynomial x (-t - 1) := by
  rw [neg_identity]
  have hc0 := negCoeff0_pos x hx hy
  have hc1 := negCoeff1_pos x hx hy
  have hc2 := negCoeff2_pos x hx hy
  have hc3 := negCoeff3_pos x hx hy
  have hc4 := negCoeff4_pos x hx hy
  have hc5 := negCoeff5_pos x hx hy
  have hc6 := negCoeff6_pos x hx hy
  positivity

theorem exterior_minor3 (x k : ℝ) (hx : 0 < x) (hy : x < 1)
    (hk : k ≤ -1 ∨ 2 ≤ k) : 0 < minor3 (numerator x k) := by
  rw [value]
  rcases hk with hn | hp
  · simpa only [show -(-1-k)-1 = k by ring] using neg_positive x (-1-k) hx (sub_pos.mpr hy) (by linarith)
  · simpa only [show (k-2)+2 = k by ring] using pos_positive x (k-2) hx (sub_pos.mpr hy) (by linarith)

end Input2ExteriorModes
