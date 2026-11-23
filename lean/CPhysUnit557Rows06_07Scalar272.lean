import CPhysUnit557Rows06_07Q272

open KWCPhys363

open scoped Matrix BigOperators

namespace CPhysUnit557Rows06_07Clearing272

noncomputable def d6 (h : ℝ) : ℝ :=
  5 * α + (α / 4 - δ) / h ^ 2 + (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h) ^ 4)

noncomputable def d7 (h : ℝ) : ℝ :=
  7 * α + (α / 4 - δ) / h ^ 2 - 4 / q h + 4 * p h / (q h) ^ 2 +
    (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h) ^ 4 + 8 * (s h) ^ 2 * h ^ 2 + 16 * h ^ 4)

noncomputable def o7 (h : ℝ) : ℝ := 3 * α - 4 / q h

noncomputable def u7 (h : ℝ) : ℝ := -3 * α + 4 / q h

theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
  let h := 2 * z / (1 + z ^ 2)
  0 < h ∧ h < 1 ∧ p h = (1 - z ^ 2) ^ 2 / (1 + z ^ 2) ^ 2 ∧
    s h = (1 - z ^ 2) / (1 + z ^ 2) ∧
    q h = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  dsimp only
  have hd : 0 < 1 + z ^ 2 := by positivity
  have hb : 0 < 1 - z ^ 2 := by nlinarith
  have hh0 : 0 < 2 * z / (1 + z ^ 2) := div_pos (by positivity) hd
  have hh1 : 2 * z / (1 + z ^ 2) < 1 := by
    apply (div_lt_one hd).2
    nlinarith [sq_nonneg (1 - z)]
  have hp : p (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) ^ 2 / (1 + z ^ 2) ^ 2 := by
    unfold p
    field_simp
    ring
  refine ⟨hh0, hh1, hp, ?_, ?_⟩
  · unfold s
    rw [hp, ← div_pow, Real.sqrt_sq (le_of_lt (div_pos hb hd))]
  · unfold q
    field_simp
    ring

theorem scalar_6_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [11268, 0, 293616, 0, 4049520, 0, 36929936, 0, 240245448, 0, 1165382352, 0, 4353284784, 0, 12833192880, 0, 30413172924, 0, 58744559712, 0, 93398362848, 0, 123043306656, 0, 134829076720, 0, 123043306656, 0, 93398362848, 0, 58744559712, 0, 30413172924, 0, 12833192880, 0, 4353284784, 0, 1165382352, 0, 240245448, 0, 36929936, 0, 4049520, 0, 293616, 0, 11268] z / (557 : ℝ) = μ z * (d6 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_6_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, 80064, 0, 1974912, 0, 22907200, 0, 166426368, 0, 850840128, 0, 3258978432, 0, 9719529408, 0, 23149384704, 0, 44795220864, 0, 71250234624, 0, 93861535872, 0, 102846228992, 0, 93861535872, 0, 71250234624, 0, 44795220864, 0, 23149384704, 0, 9719529408, 0, 3258978432, 0, 850840128, 0, 166426368, 0, 22907200, 0, 1974912, 0, 80064, 0, 0] z / (557 : ℝ) = μ z * (4 * α) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_30_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -80064, 0, -1974912, 0, -22907200, 0, -166426368, 0, -850840128, 0, -3258978432, 0, -9719529408, 0, -23149384704, 0, -44795220864, 0, -71250234624, 0, -93861535872, 0, -102846228992, 0, -93861535872, 0, -71250234624, 0, -44795220864, 0, -23149384704, 0, -9719529408, 0, -3258978432, 0, -850840128, 0, -166426368, 0, -22907200, 0, -1974912, 0, -80064, 0, 0] z / (557 : ℝ) = μ z * (-4 * α) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_30_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [11268, 0, 293616, 0, 4049520, 0, 36929936, 0, 240245448, 0, 1165382352, 0, 4353284784, 0, 12833192880, 0, 30413172924, 0, 58744559712, 0, 93398362848, 0, 123043306656, 0, 134829076720, 0, 123043306656, 0, 93398362848, 0, 58744559712, 0, 30413172924, 0, 12833192880, 0, 4353284784, 0, 1165382352, 0, 240245448, 0, 36929936, 0, 4049520, 0, 293616, 0, 11268] z / (557 : ℝ) = μ z * (d6 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_7_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] z / (557 : ℝ) = μ z * (d7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_7_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] z / (557 : ℝ) = μ z * (o7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_7_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, 20160, 0, 390336, 0, 3486528, 0, 19019904, 0, 70507584, 0, 186107328, 0, 352972224, 0, 462104064, 0, 341995392, 0, -68876928, 0, -567655296, 0, -794836224, 0, -567655296, 0, -68876928, 0, 341995392, 0, 462104064, 0, 352972224, 0, 186107328, 0, 70507584, 0, 19019904, 0, 3486528, 0, 390336, 0, 20160, 0, 0] z / (557 : ℝ) = μ z * (u7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_7_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, 60048, 0, 1481184, 0, 17180400, 0, 124819776, 0, 638130096, 0, 2444233824, 0, 7289647056, 0, 17362038528, 0, 33596415648, 0, 53437675968, 0, 70396151904, 0, 77134671744, 0, 70396151904, 0, 53437675968, 0, 33596415648, 0, 17362038528, 0, 7289647056, 0, 2444233824, 0, 638130096, 0, 124819776, 0, 17180400, 0, 1481184, 0, 60048, 0, 0] z / (557 : ℝ) = μ z * (3 * α) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_31_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] z / (557 : ℝ) = μ z * (-u7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_31_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -60048, 0, -1481184, 0, -17180400, 0, -124819776, 0, -638130096, 0, -2444233824, 0, -7289647056, 0, -17362038528, 0, -33596415648, 0, -53437675968, 0, -70396151904, 0, -77134671744, 0, -70396151904, 0, -53437675968, 0, -33596415648, 0, -17362038528, 0, -7289647056, 0, -2444233824, 0, -638130096, 0, -124819776, 0, -17180400, 0, -1481184, 0, -60048, 0, 0] z / (557 : ℝ) = μ z * (-3 * α) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_31_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [11268, 0, 494064, 0, 8780016, 0, 89717392, 0, 611137992, 0, 3008077776, 0, 11243456304, 0, 32978196144, 0, 77636150460, 0, 149018992224, 0, 235761078240, 0, 309631067808, 0, 338931862256, 0, 309631067808, 0, 235761078240, 0, 149018992224, 0, 77636150460, 0, 32978196144, 0, 11243456304, 0, 3008077776, 0, 611137992, 0, 89717392, 0, 8780016, 0, 494064, 0, 11268] z / (557 : ℝ) = μ z * (d7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

theorem scalar_31_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    B557.pev [0, 0, -20160, 0, -390336, 0, -3486528, 0, -19019904, 0, -70507584, 0, -186107328, 0, -352972224, 0, -462104064, 0, -341995392, 0, 68876928, 0, 567655296, 0, 794836224, 0, 567655296, 0, 68876928, 0, -341995392, 0, -462104064, 0, -352972224, 0, -186107328, 0, -70507584, 0, -19019904, 0, -3486528, 0, -390336, 0, -20160, 0, 0] z / (557 : ℝ) = μ z * (o7 h) := by
  dsimp only
  obtain ⟨hh0, hh1, hp, hs, hq⟩ := chart z hz0 hz1
  simp only [d6, d7, o7, u7, hp, hs, hq, μ, α, δ, B557.pev_cons, B557.pev_nil]
  have hd : 1 + z ^ 2 ≠ 0 := ne_of_gt (by positivity : 0 < 1 + z ^ 2)
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4)
  norm_num only [Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one]
  field_simp [hd, hk, ne_of_gt hz0]
  ring

end CPhysUnit557Rows06_07Clearing272
