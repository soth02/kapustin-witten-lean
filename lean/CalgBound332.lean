import Controls315

/-!
# Job energy-stepc3-h2-calg2-repair-lean-332: `CalgBound 2` from the slot Gram identity

`mult A P w = pack (normalize (orderedRows A P w.1 w.2 0 0))`. Route (084 E-I3, review-named mechanism):
1. Gram identity of the pinned bracket: `|[u,v]|^2 = |u|^2 |v|^2 - (u.v)^2`, hence `|[u,v]| <= |u| |v|`.
2. `‖mult A P w‖^2 = sum_k |row_k|^2` (pack is the coordinate isometry, normalize a signed row permutation).
3. Each of the eight rows of `orderedRows A 0 a b 0 0` (resp. `orderedRows 0 P a b 0 0`) is a signed sum of four
   bracket atoms `[A_i, a_j]`, `[A_i, b_j]` (resp. `[P_i, b_j]`, `[b_i, P_j]`, `[a_i, P_j]`), each atom appearing
   once; four-term Cauchy-Schwarz gives `sum_k |row_k|^2 <= 4 |A|^2 |w|^2` (resp. `4 |P|^2 |w|^2`).
4. `mult A P w = mult A 0 w + mult 0 P w` and the triangle inequality: `‖mult A P w‖ <= 2 (|A| + |P|) |w|`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.Calg332

open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWA3StaticSlices KWEnergyStepC3H2Model315

/-- Squared Euclidean norm of a `Vec`. -/
def vsq (u : Vec) : ℝ := ∑ m, u m ^ 2

theorem vsq_expand (u : Vec) : vsq u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simp [vsq, Fin.sum_univ_succ]; ring

theorem vsq_nonneg (u : Vec) : 0 ≤ vsq u := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem vsq_neg (u : Vec) : vsq (-u) = vsq u := by simp [vsq]

/-- **Slot Gram identity of the pinned bracket** (084 T3): `|[u,v]|^2 = |u|^2 |v|^2 - (u.v)^2`. -/
theorem bracket_gram (u v : Vec) :
    vsq (bracket u v) = vsq u * vsq v - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 := by
  simp only [vsq_expand]; simp [bracket]; ring

theorem vsq_bracket_le (u v : Vec) : vsq (bracket u v) ≤ vsq u * vsq v := by
  rw [bracket_gram]; linarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]

theorem bracket_zero_right (u : Vec) : bracket u 0 = 0 := by
  funext k; fin_cases k <;> simp [bracket]

theorem bracket_zero_left (u : Vec) : bracket 0 u = 0 := by
  funext k; fin_cases k <;> simp [bracket]

/-- Norm-square of the packed output as the finite row sum. -/
theorem norm_pack_sq (r : KWAlignedAugmentedSource.Value) :
    ‖KWA3OutputL2.pack r‖ ^ 2 = ∑ k, vsq (r k) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [KWA3OutputL2.pack_component, vsq, Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]

/-- `normalize` is a signed row permutation. -/
theorem sum_vsq_normalize (r : KWAlignedAugmentedSource.Value) :
    ∑ k, vsq (KWA3StaticTimeSplit.normalize r k) = ∑ k, vsq (r k) := by
  simp only [Fin.sum_univ_eight, KWA3StaticTimeSplit.normalize]
  simp [vsq_neg]; ring

/-- **The Gram identity over the multL entries**: `‖mult A P w‖^2` is the finite sum of the squared rows. -/
theorem norm_mult_sq (A P : Fields) (w : Fields × Fields) :
    ‖mult A P w‖ ^ 2 = ∑ k, vsq (orderedRows A P w.1 w.2 0 0 k) := by
  rw [mult, norm_pack_sq, sum_vsq_normalize]

/-! ## Four-term Cauchy-Schwarz -/

theorem four_sq_q (x y z t : ℝ) : (x - y + (z - t)) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2) := by
  nlinarith [sq_nonneg (x + y), sq_nonneg (x - z), sq_nonneg (x + t), sq_nonneg (y + z), sq_nonneg (y - t),
    sq_nonneg (z + t)]

theorem four_sq_s (x y z t : ℝ) : (x + y + z + t) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + t ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - t), sq_nonneg (y - z), sq_nonneg (y - t),
    sq_nonneg (z - t)]

theorem vsq_q (x y z t : Vec) : vsq (x - y + (z - t)) ≤ 4 * (vsq x + vsq y + vsq z + vsq t) := by
  simp only [vsq_expand, Pi.add_apply, Pi.sub_apply]
  have h0 := four_sq_q (x 0) (y 0) (z 0) (t 0)
  have h1 := four_sq_q (x 1) (y 1) (z 1) (t 1)
  have h2 := four_sq_q (x 2) (y 2) (z 2) (t 2)
  linarith

theorem vsq_s (x y z t : Vec) : vsq (x + y + z + t) ≤ 4 * (vsq x + vsq y + vsq z + vsq t) := by
  simp only [vsq_expand, Pi.add_apply]
  have h0 := four_sq_s (x 0) (y 0) (z 0) (t 0)
  have h1 := four_sq_s (x 1) (y 1) (z 1) (t 1)
  have h2 := four_sq_s (x 2) (y 2) (z 2) (t 2)
  linarith

theorem vsq_ns (x y z t : Vec) : vsq (-(x + y + z + t)) ≤ 4 * (vsq x + vsq y + vsq z + vsq t) := by
  rw [vsq_neg]; exact vsq_s x y z t

/-! ## The eight rows at `P = 0` (bracket atoms `[A_i,a_j]`, `[A_i,b_j]`) -/

section RowsA
variable (A a b : Fields)

theorem rowA0 : orderedRows A 0 a b 0 0 0 =
    bracket (A 0) (a 1) - bracket (A 1) (a 0) + (bracket (A 2) (b 3) - bracket (A 3) (b 2)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowA1 : orderedRows A 0 a b 0 0 1 =
    bracket (A 0) (a 2) - bracket (A 2) (a 0) + (bracket (A 3) (b 1) - bracket (A 1) (b 3)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowA2 : orderedRows A 0 a b 0 0 2 =
    bracket (A 0) (a 3) - bracket (A 3) (a 0) + (bracket (A 1) (b 2) - bracket (A 2) (b 1)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowA3 : orderedRows A 0 a b 0 0 3 =
    bracket (A 1) (a 2) - bracket (A 2) (a 1) + (bracket (A 0) (b 3) - bracket (A 3) (b 0)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowA4 : orderedRows A 0 a b 0 0 4 =
    bracket (A 1) (a 3) - bracket (A 3) (a 1) + (bracket (A 2) (b 0) - bracket (A 0) (b 2)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowA5 : orderedRows A 0 a b 0 0 5 =
    bracket (A 2) (a 3) - bracket (A 3) (a 2) + (bracket (A 0) (b 1) - bracket (A 1) (b 0)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowA6 : orderedRows A 0 a b 0 0 6 =
    -(bracket (A 0) (b 0) + bracket (A 1) (b 1) + bracket (A 2) (b 2) + bracket (A 3) (b 3)) := by
  simp [orderedRows, linearG, cov, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowA7 : orderedRows A 0 a b 0 0 7 =
    bracket (A 0) (a 0) + bracket (A 1) (a 1) + bracket (A 2) (a 2) + bracket (A 3) (a 3) := by
  simp [orderedRows, gaugeS, cov, bracket_zero_left, bracket_zero_right] <;> abel

/-- Row-sum bound at `P = 0`: `sum_k |row_k|^2 <= 4 (sum_ij |[A_i,a_j]|^2 + sum_ij |[A_i,b_j]|^2) <= 4|A|^2(|a|^2+|b|^2)`. -/
theorem sumA : ∑ k, vsq (orderedRows A 0 a b 0 0 k) ≤
    4 * ((∑ i, vsq (A i)) * (∑ j, vsq (a j)) + (∑ i, vsq (A i)) * (∑ j, vsq (b j))) := by
  rw [Fin.sum_univ_eight, rowA0, rowA1, rowA2, rowA3, rowA4, rowA5, rowA6, rowA7, Finset.sum_mul_sum,
    Finset.sum_mul_sum]
  simp only [Fin.sum_univ_four]
  have q0 := vsq_q (bracket (A 0) (a 1)) (bracket (A 1) (a 0)) (bracket (A 2) (b 3)) (bracket (A 3) (b 2))
  have q1 := vsq_q (bracket (A 0) (a 2)) (bracket (A 2) (a 0)) (bracket (A 3) (b 1)) (bracket (A 1) (b 3))
  have q2 := vsq_q (bracket (A 0) (a 3)) (bracket (A 3) (a 0)) (bracket (A 1) (b 2)) (bracket (A 2) (b 1))
  have q3 := vsq_q (bracket (A 1) (a 2)) (bracket (A 2) (a 1)) (bracket (A 0) (b 3)) (bracket (A 3) (b 0))
  have q4 := vsq_q (bracket (A 1) (a 3)) (bracket (A 3) (a 1)) (bracket (A 2) (b 0)) (bracket (A 0) (b 2))
  have q5 := vsq_q (bracket (A 2) (a 3)) (bracket (A 3) (a 2)) (bracket (A 0) (b 1)) (bracket (A 1) (b 0))
  have q6 := vsq_ns (bracket (A 0) (b 0)) (bracket (A 1) (b 1)) (bracket (A 2) (b 2)) (bracket (A 3) (b 3))
  have q7 := vsq_s (bracket (A 0) (a 0)) (bracket (A 1) (a 1)) (bracket (A 2) (a 2)) (bracket (A 3) (a 3))
  have e : ∀ i j : Fin 4, vsq (bracket (A i) (a j)) ≤ vsq (A i) * vsq (a j) := fun i j => vsq_bracket_le _ _
  have f : ∀ i j : Fin 4, vsq (bracket (A i) (b j)) ≤ vsq (A i) * vsq (b j) := fun i j => vsq_bracket_le _ _
  have := e 0 0; have := e 0 1; have := e 0 2; have := e 0 3
  have := e 1 0; have := e 1 1; have := e 1 2; have := e 1 3
  have := e 2 0; have := e 2 1; have := e 2 2; have := e 2 3
  have := e 3 0; have := e 3 1; have := e 3 2; have := e 3 3
  have := f 0 0; have := f 0 1; have := f 0 2; have := f 0 3
  have := f 1 0; have := f 1 1; have := f 1 2; have := f 1 3
  have := f 2 0; have := f 2 1; have := f 2 2; have := f 2 3
  have := f 3 0; have := f 3 1; have := f 3 2; have := f 3 3
  linarith

end RowsA

/-! ## The eight rows at `A = 0` (bracket atoms `[P_i,b_j]`, `[b_i,P_j]`, `[a_i,P_j]`) -/

section RowsP
variable (P a b : Fields)

theorem rowP0 : orderedRows 0 P a b 0 0 0 =
    (-bracket (b 0) (P 1)) - bracket (P 0) (b 1) + (bracket (a 2) (P 3) - bracket (a 3) (P 2)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowP1 : orderedRows 0 P a b 0 0 1 =
    (-bracket (b 0) (P 2)) - bracket (P 0) (b 2) + (bracket (a 3) (P 1) - bracket (a 1) (P 3)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowP2 : orderedRows 0 P a b 0 0 2 =
    (-bracket (b 0) (P 3)) - bracket (P 0) (b 3) + (bracket (a 1) (P 2) - bracket (a 2) (P 1)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowP3 : orderedRows 0 P a b 0 0 3 =
    (-bracket (b 1) (P 2)) - bracket (P 1) (b 2) + (bracket (a 0) (P 3) - bracket (a 3) (P 0)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowP4 : orderedRows 0 P a b 0 0 4 =
    (-bracket (b 1) (P 3)) - bracket (P 1) (b 3) + (bracket (a 2) (P 0) - bracket (a 0) (P 2)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowP5 : orderedRows 0 P a b 0 0 5 =
    (-bracket (b 2) (P 3)) - bracket (P 2) (b 3) + (bracket (a 0) (P 1) - bracket (a 1) (P 0)) := by
  simp [orderedRows, linearQ, linearC, linearB, cov, hodge, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowP6 : orderedRows 0 P a b 0 0 6 =
    -(bracket (a 0) (P 0) + bracket (a 1) (P 1) + bracket (a 2) (P 2) + bracket (a 3) (P 3)) := by
  simp [orderedRows, linearG, cov, bracket_zero_left, bracket_zero_right] <;> abel

theorem rowP7 : orderedRows 0 P a b 0 0 7 =
    bracket (P 0) (b 0) + bracket (P 1) (b 1) + bracket (P 2) (b 2) + bracket (P 3) (b 3) := by
  simp [orderedRows, gaugeS, cov, bracket_zero_left, bracket_zero_right] <;> abel

theorem vsq_q' (x y z t : Vec) : vsq ((-x) - y + (z - t)) ≤ 4 * (vsq x + vsq y + vsq z + vsq t) := by
  have h := vsq_q (-x) y z t; rwa [vsq_neg] at h

theorem sumP : ∑ k, vsq (orderedRows 0 P a b 0 0 k) ≤
    4 * ((∑ i, vsq (P i)) * (∑ j, vsq (a j)) + (∑ i, vsq (P i)) * (∑ j, vsq (b j))) := by
  rw [Fin.sum_univ_eight, rowP0, rowP1, rowP2, rowP3, rowP4, rowP5, rowP6, rowP7, Finset.sum_mul_sum,
    Finset.sum_mul_sum]
  simp only [Fin.sum_univ_four]
  have q0 := vsq_q' (bracket (b 0) (P 1)) (bracket (P 0) (b 1)) (bracket (a 2) (P 3)) (bracket (a 3) (P 2))
  have q1 := vsq_q' (bracket (b 0) (P 2)) (bracket (P 0) (b 2)) (bracket (a 3) (P 1)) (bracket (a 1) (P 3))
  have q2 := vsq_q' (bracket (b 0) (P 3)) (bracket (P 0) (b 3)) (bracket (a 1) (P 2)) (bracket (a 2) (P 1))
  have q3 := vsq_q' (bracket (b 1) (P 2)) (bracket (P 1) (b 2)) (bracket (a 0) (P 3)) (bracket (a 3) (P 0))
  have q4 := vsq_q' (bracket (b 1) (P 3)) (bracket (P 1) (b 3)) (bracket (a 2) (P 0)) (bracket (a 0) (P 2))
  have q5 := vsq_q' (bracket (b 2) (P 3)) (bracket (P 2) (b 3)) (bracket (a 0) (P 1)) (bracket (a 1) (P 0))
  have q6 := vsq_ns (bracket (a 0) (P 0)) (bracket (a 1) (P 1)) (bracket (a 2) (P 2)) (bracket (a 3) (P 3))
  have q7 := vsq_s (bracket (P 0) (b 0)) (bracket (P 1) (b 1)) (bracket (P 2) (b 2)) (bracket (P 3) (b 3))
  have e : ∀ i j : Fin 4, vsq (bracket (a i) (P j)) ≤ vsq (P j) * vsq (a i) := fun i j => by
    rw [mul_comm]; exact vsq_bracket_le _ _
  have f : ∀ i j : Fin 4, vsq (bracket (P i) (b j)) ≤ vsq (P i) * vsq (b j) := fun i j => vsq_bracket_le _ _
  have g : ∀ i j : Fin 4, vsq (bracket (b i) (P j)) ≤ vsq (P j) * vsq (b i) := fun i j => by
    rw [mul_comm]; exact vsq_bracket_le _ _
  have := e 0 0; have := e 0 1; have := e 0 2; have := e 0 3
  have := e 1 0; have := e 1 1; have := e 1 2; have := e 1 3
  have := e 2 0; have := e 2 1; have := e 2 2; have := e 2 3
  have := e 3 0; have := e 3 1; have := e 3 2; have := e 3 3
  have := f 0 0; have := f 0 1; have := f 0 2; have := f 0 3
  have := f 1 1; have := f 1 2; have := f 1 3
  have := f 2 2; have := f 2 3
  have := f 3 3
  have := g 0 1; have := g 0 2; have := g 0 3; have := g 1 2; have := g 1 3; have := g 2 3
  have n : ∀ i j : Fin 4, 0 ≤ vsq (P i) * vsq (b j) := fun i j => mul_nonneg (vsq_nonneg _) (vsq_nonneg _)
  have := n 1 0; have := n 2 0; have := n 3 0; have := n 2 1; have := n 3 1; have := n 3 2
  linarith

end RowsP

/-! ## Assembly -/

theorem fnorm_sq (A : Fields) : fnorm A ^ 2 = ∑ i, vsq (A i) := by
  rw [fnorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]; rfl

theorem wnorm_sq (w : Fields × Fields) : wnorm w ^ 2 = ∑ j, vsq (w.1 j) + ∑ j, vsq (w.2 j) := by
  rw [wnorm, Real.sq_sqrt (add_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))))]; rfl

theorem fnorm_nonneg (A : Fields) : 0 ≤ fnorm A := Real.sqrt_nonneg _
theorem wnorm_nonneg (w : Fields × Fields) : 0 ≤ wnorm w := Real.sqrt_nonneg _

/-- `‖M(A,0) w‖ <= 2 |A| |w|`. -/
theorem norm_mult_A (A : Fields) (w : Fields × Fields) : ‖mult A 0 w‖ ≤ 2 * fnorm A * wnorm w := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (fnorm_nonneg _)) (wnorm_nonneg _))).mp ?_
  rw [norm_mult_sq, mul_pow, mul_pow, fnorm_sq, wnorm_sq]
  have h := sumA A w.1 w.2
  nlinarith [h]

/-- `‖M(0,P) w‖ <= 2 |P| |w|`. -/
theorem norm_mult_P (P : Fields) (w : Fields × Fields) : ‖mult 0 P w‖ ≤ 2 * fnorm P * wnorm w := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (fnorm_nonneg _)) (wnorm_nonneg _))).mp ?_
  rw [norm_mult_sq, mul_pow, mul_pow, fnorm_sq, wnorm_sq]
  have h := sumP P w.1 w.2
  nlinarith [h]

/-- Background additivity of the zero-jet row map (from the accepted `orderedRows_sub_bg`). -/
theorem orderedRows_split (A P a b : Fields) :
    orderedRows A P a b 0 0 = orderedRows A 0 a b 0 0 + orderedRows 0 P a b 0 0 := by
  have h := orderedRows_sub_bg A P 0 P a b 0 0
  rw [sub_zero, sub_self] at h
  exact sub_eq_iff_eq_add.mp h

theorem mult_split (A P : Fields) (w : Fields × Fields) : mult A P w = mult A 0 w + mult 0 P w := by
  simp only [mult]; rw [orderedRows_split, normalize_add, pack_add]

/-- **Primary event (i): `C_alg = 2`.** -/
theorem calgBound_two : CalgBound 2 := by
  intro A P w
  rw [mult_split]
  calc ‖mult A 0 w + mult 0 P w‖ ≤ ‖mult A 0 w‖ + ‖mult 0 P w‖ := norm_add_le _ _
    _ ≤ 2 * fnorm A * wnorm w + 2 * fnorm P * wnorm w := add_le_add (norm_mult_A A w) (norm_mult_P P w)
    _ = 2 * (fnorm A + fnorm P) * wnorm w := by ring

end KWEnergyStepC3H2Model315.Calg332
