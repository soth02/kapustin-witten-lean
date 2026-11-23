import Input2ExteriorNumerator

noncomputable section
namespace Input2ExteriorModes

noncomputable def minor4 (p : Fin 4 → Fin 4 → ℝ) : ℝ :=
  p 0 0 * (p 1 1 * (p 2 2 * p 3 3 - p 2 3 ^ 2) - p 1 2 * (p 1 2 * p 3 3 - p 2 3 * p 1 3) +
        p 1 3 * (p 1 2 * p 2 3 - p 2 2 * p 1 3)) -
      p 0 1 * (p 0 1 * (p 2 2 * p 3 3 - p 2 3 ^ 2) - p 1 2 * (p 0 2 * p 3 3 - p 2 3 * p 0 3) +
        p 1 3 * (p 0 2 * p 2 3 - p 2 2 * p 0 3)) +
      p 0 2 * (p 0 1 * (p 1 2 * p 3 3 - p 2 3 * p 1 3) - p 1 1 * (p 0 2 * p 3 3 - p 2 3 * p 0 3) +
        p 1 3 * (p 0 2 * p 1 3 - p 1 2 * p 0 3)) -
      p 0 3 * (p 0 1 * (p 1 2 * p 2 3 - p 2 2 * p 1 3) - p 1 1 * (p 0 2 * p 2 3 - p 2 2 * p 0 3) +
        p 1 2 * (p 0 2 * p 1 3 - p 1 2 * p 0 3))

private noncomputable def polynomial (x k : ℝ) : ℝ :=
  4*x^2*(x - 1)^2*(65536*k^8*x^4 - 262144*k^7*x^5 - 262144*k^7*x^4 + 262144*k^6*x^6 + 1064960*k^6*x^5 - 344064*k^6*x^4 + 720896*k^6*x^3 - 1622016*k^5*x^6 + 983040*k^5*x^5 - 81920*k^5*x^4 - 2162688*k^5*x^3 + 557056*k^4*x^7 + 1598976*k^4*x^6 - 6208512*k^4*x^5 + 7259648*k^4*x^4 - 2871296*k^4*x^3 + 2351104*k^4*x^2 - 2870272*k^3*x^7 + 8662016*k^3*x^6 - 7541760*k^3*x^5 - 93184*k^3*x^4 + 5234688*k^3*x^3 - 4702208*k^3*x^2 + 1164288*k^2*x^8 + 1295424*k^2*x^7 - 14233536*k^2*x^6 + 26333120*k^2*x^5 - 26730816*k^2*x^4 + 17282304*k^2*x^3 - 7465984*k^2*x^2 + 2617344*k^2*x - 2401344*k*x^8 + 9498496*k*x^7 - 18439168*k*x^6 + 19102080*k*x^5 - 4885440*k*x^4 - 8120576*k*x^3 + 7863296*k*x^2 - 2617344*k*x + 1292769*x^8 - 7590612*x^7 + 21462982*x^6 - 36608772*x^5 + 41704321*x^4 - 33448752*x^3 + 17671648*x^2 - 5001984*x + 518400)

private theorem value (x k : ℝ) : minor4 (numerator x k) = polynomial x k := by
  simp only [minor4, numerator, polynomial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

private noncomputable def posCoeff0 (x : ℝ) : ℝ :=
  (x^2)*((1 - x)^3)*(2073600*(1-x)^7 + 17519616*x*(1-x)^6 + 78713728*x^2*(1-x)^5 + 189721664*x^3*(1-x)^4 + 231938244*x^4*(1-x)^3 + 161017472*x^5*(1-x)^2 + 67396608*x^6*(1-x) + 7274496*x^7)

private theorem posCoeff0_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff0 x := by
  unfold posCoeff0
  positivity

private noncomputable def posCoeff1 (x : ℝ) : ℝ :=
  ((1 - x)^3)*(x^3)*(31408128*(1-x)^6 + 207089664*x*(1-x)^5 + 572328960*x^2*(1-x)^4 + 840329472*x^3*(1-x)^3 + 684281344*x^4*(1-x)^2 + 288616448*x^5*(1-x) + 38993920*x^6)

private theorem posCoeff1_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff1 x := by
  unfold posCoeff1
  positivity

private noncomputable def posCoeff2 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^3)*(10469376*(1-x)^7 + 156274688*x*(1-x)^6 + 636908544*x^2*(1-x)^5 + 1203220224*x^3*(1-x)^4 + 1163465472*x^4*(1-x)^3 + 552966144*x^5*(1-x)^2 + 98009088*x^6*(1-x) + 1048576*x^7)

private theorem posCoeff2_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff2 x := by
  unfold posCoeff2
  positivity

private noncomputable def posCoeff3 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^4)*(56426496*(1-x)^5 + 326533120*x*(1-x)^4 + 623054848*x^2*(1-x)^3 + 497049600*x^3*(1-x)^2 + 142999552*x^4*(1-x) + 5242880*x^5)

private theorem posCoeff3_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff3 x := by
  unfold posCoeff3
  positivity

private noncomputable def posCoeff4 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^4)*(9404416*(1-x)^5 + 122044416*x*(1-x)^4 + 337319936*x^2*(1-x)^3 + 350214144*x^3*(1-x)^2 + 134053888*x^4*(1-x) + 10747904*x^5)

private theorem posCoeff4_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff4 x := by
  unfold posCoeff4
  positivity

private noncomputable def posCoeff5 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^5)*(25952256*(1-x)^3 + 90374144*x*(1-x)^2 + 69861376*x^2*(1-x) + 11534336*x^3)

private theorem posCoeff5_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff5 x := by
  unfold posCoeff5
  positivity

private noncomputable def posCoeff6 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^5)*(2883584*(1-x)^3 + 21954560*x*(1-x)^2 + 24838144*x^2*(1-x) + 6815744*x^3)

private theorem posCoeff6_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff6 x := by
  unfold posCoeff6
  positivity

private noncomputable def posCoeff7 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^6)*(3145728*(1-x) + 2097152*x)

private theorem posCoeff7_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff7 x := by
  unfold posCoeff7
  positivity

private noncomputable def posCoeff8 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^6)*(262144)

private theorem posCoeff8_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < posCoeff8 x := by
  unfold posCoeff8
  positivity

private theorem pos_identity (x t : ℝ) : polynomial x (t + 2) =
    posCoeff0 x + posCoeff1 x*t^1 + posCoeff2 x*t^2 + posCoeff3 x*t^3 + posCoeff4 x*t^4 + posCoeff5 x*t^5 + posCoeff6 x*t^6 + posCoeff7 x*t^7 + posCoeff8 x*t^8 := by
  unfold polynomial posCoeff0 posCoeff1 posCoeff2 posCoeff3 posCoeff4 posCoeff5 posCoeff6 posCoeff7 posCoeff8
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
  have hc7 := posCoeff7_pos x hx hy
  have hc8 := posCoeff8_pos x hx hy
  positivity

private noncomputable def negCoeff0 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^2)*(2073600*(1-x)^8 + 17519616*x*(1-x)^7 + 102159232*x^2*(1-x)^6 + 308091968*x^3*(1-x)^5 + 585215172*x^4*(1-x)^4 + 695259008*x^5*(1-x)^3 + 514827264*x^6*(1-x)^2 + 201719808*x^7*(1-x) + 37748736*x^8)

private theorem negCoeff0_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff0 x := by
  unfold negCoeff0
  positivity

private noncomputable def negCoeff1 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^3)*(31408128*(1-x)^7 + 222720000*x*(1-x)^6 + 799288320*x^2*(1-x)^5 + 1680711936*x^3*(1-x)^4 + 2223739904*x^4*(1-x)^3 + 1818861568*x^5*(1-x)^2 + 825098240*x^6*(1-x) + 176160768*x^7)

private theorem negCoeff1_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff1 x := by
  unfold negCoeff1
  positivity

private noncomputable def negCoeff2 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^3)*(10469376*(1-x)^7 + 156274688*x*(1-x)^6 + 784954368*x^2*(1-x)^5 + 2027499264*x^3*(1-x)^4 + 3112944384*x^4*(1-x)^3 + 2857224192*x^5*(1-x)^2 + 1478197248*x^6*(1-x) + 350224384*x^7)

private theorem negCoeff2_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff2 x := by
  unfold negCoeff2
  positivity

private noncomputable def negCoeff3 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^4)*(56426496*(1-x)^5 + 359432192*x*(1-x)^4 + 1017122816*x^2*(1-x)^3 + 1472446464*x^3*(1-x)^2 + 1125908480*x^4*(1-x) + 387973120*x^5)

private theorem negCoeff3_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff3 x := by
  unfold negCoeff3
  positivity

private noncomputable def negCoeff4 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^4)*(9404416*(1-x)^5 + 122044416*x*(1-x)^4 + 459216896*x^2*(1-x)^3 + 795531264*x^3*(1-x)^2 + 709132288*x^4*(1-x) + 262406144*x^5)

private theorem negCoeff4_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff4 x := by
  unfold negCoeff4
  positivity

private noncomputable def negCoeff5 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^5)*(25952256*(1-x)^3 + 106627072*x*(1-x)^2 + 179044352*x^2*(1-x) + 111149056*x^3)

private theorem negCoeff5_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff5 x := by
  unfold negCoeff5
  positivity

private noncomputable def negCoeff6 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^5)*(2883584*(1-x)^3 + 21954560*x*(1-x)^2 + 46858240*x^2*(1-x) + 28835840*x^3)

private theorem negCoeff6_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff6 x := by
  unfold negCoeff6
  positivity

private noncomputable def negCoeff7 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^6)*(3145728*(1-x) + 4194304*x)

private theorem negCoeff7_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff7 x := by
  unfold negCoeff7
  positivity

private noncomputable def negCoeff8 (x : ℝ) : ℝ :=
  ((1 - x)^2)*(x^6)*(262144)

private theorem negCoeff8_pos (x : ℝ) (hx : 0 < x) (hy : 0 < 1-x) :
    0 < negCoeff8 x := by
  unfold negCoeff8
  positivity

private theorem neg_identity (x t : ℝ) : polynomial x (-t - 1) =
    negCoeff0 x + negCoeff1 x*t^1 + negCoeff2 x*t^2 + negCoeff3 x*t^3 + negCoeff4 x*t^4 + negCoeff5 x*t^5 + negCoeff6 x*t^6 + negCoeff7 x*t^7 + negCoeff8 x*t^8 := by
  unfold polynomial negCoeff0 negCoeff1 negCoeff2 negCoeff3 negCoeff4 negCoeff5 negCoeff6 negCoeff7 negCoeff8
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
  have hc7 := negCoeff7_pos x hx hy
  have hc8 := negCoeff8_pos x hx hy
  positivity

theorem exterior_minor4 (x k : ℝ) (hx : 0 < x) (hy : x < 1)
    (hk : k ≤ -1 ∨ 2 ≤ k) : 0 < minor4 (numerator x k) := by
  rw [value]
  rcases hk with hn | hp
  · simpa only [show -(-1-k)-1 = k by ring] using neg_positive x (-1-k) hx (sub_pos.mpr hy) (by linarith)
  · simpa only [show (k-2)+2 = k by ring] using pos_positive x (k-2) hx (sub_pos.mpr hy) (by linarith)

end Input2ExteriorModes
