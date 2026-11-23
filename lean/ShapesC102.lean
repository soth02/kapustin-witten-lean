/-
Packet 102, lane C (part 1/2) -- the 27 normalized shape memberships.

Each of the 26 distinct RAW `KWSparse097.Rtab097N` expressions, plus the default
`0`, is shown to lie in the parent-frozen family `KWRFamily102.RFamily102`
under `0 < h`, `0 < s`, `h^2 + s^2 = 1` and nothing else.  Every apparent pole
is cancelled BEFORE any absolute value is taken: the certificate multiplier of
`h^2 + s^2 - 1` is displayed in each `linear_combination`.
-/
import RFamilyData102

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace KWShapesC102

open KWRFamily102 KWSparse097 KWPhysK2096

theorem shape00 {h s : ℝ} : RFamily102 h s 0 := Or.inl rfl

theorem shape01 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (1 : ℝ) / s ^ 2 + (2 : ℝ) * s ^ 2 / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inr (Or.inl (by linear_combination (norm := (field_simp; ring)) (-1 / 2) * hps))

theorem shape02 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (h ^ 2 / s + s - (1 : ℝ) / s) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inl (by linear_combination (norm := (field_simp; ring)) (1 / s) * hps)

theorem shape03 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-(2 : ℝ) * h - (2 : ℝ) * s ^ 2 / h + (2 : ℝ) / h) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inl (by linear_combination (norm := (field_simp; ring)) (-2 / h) * hps)

theorem shape04 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s ((2 : ℝ) * h + (2 : ℝ) * s ^ 2 / h - (2 : ℝ) / h) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inl (by linear_combination (norm := (field_simp; ring)) (2 / h) * hps)

theorem shape05 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (h ^ 2 / (2 : ℝ) + s ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + (1 : ℝ) / s ^ 2 + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inr (Or.inr (Or.inl (by linear_combination (norm := (field_simp; ring)) (1 / 2 + 1 / h ^ 2) * hps)))

theorem shape06 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-h ^ 2 / s - s + (1 : ℝ) / s) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inl (by linear_combination (norm := (field_simp; ring)) (-1 / s) * hps)

theorem shape07 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (h / s + s / h - (1 : ℝ) / (h * s)) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inl (by linear_combination (norm := (field_simp; ring)) (1 / (h * s)) * hps)

theorem shape08 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-(1 : ℝ) + s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : (-(1 : ℝ) + s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) = (-2 : ℝ) := by
    linear_combination (norm := (field_simp; ring)) (1 / h ^ 2) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
  rw [e]
  norm_num

theorem shape09 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-h / s - s / h + (1 : ℝ) / (h * s)) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inl (by linear_combination (norm := (field_simp; ring)) (-1 / (h * s)) * hps)

theorem shape10 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s ((1 : ℝ) - s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : ((1 : ℝ) - s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) = (2 : ℝ) := by
    linear_combination (norm := (field_simp; ring)) (-1 / h ^ 2) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
  rw [e]
  norm_num

theorem shape11 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-h ^ 2 / (2 : ℝ) - s ^ 2 / (2 : ℝ) + (1 : ℝ) / (2 : ℝ) + (2 : ℝ) * s ^ 2 / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination (norm := (field_simp; ring)) (-1 / 2) * hps))))

theorem shape12 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-h ^ 3 / s ^ 3 - h / s + h / s ^ 3) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inl (by linear_combination (norm := (field_simp; ring)) (-h / s ^ 3) * hps)

theorem shape13 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-(2 : ℝ) * h) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : (-(2 : ℝ) * h) = -(2 * h) := by
    ring
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
  rw [e, abs_neg, abs_of_pos (by linarith : (0:ℝ) < 2 * h)]

theorem shape14 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s ((2 : ℝ) * h) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : ((2 : ℝ) * h) = 2 * h := by
    ring
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))))
  rw [e, abs_of_pos (by linarith : (0:ℝ) < 2 * h)]

theorem shape15 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (h ^ 2 / (2 : ℝ) + s ^ 2 / (2 : ℝ) + (5 : ℝ) / (2 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination (norm := (field_simp; ring)) (1 / 2 + 1 / h ^ 2) * hps)))))

theorem shape16 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-(4 : ℝ) * h ^ 2 + (1 : ℝ) + s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : (-(4 : ℝ) * h ^ 2 + (1 : ℝ) + s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) = -(4 * h ^ 2) := by
    linear_combination (norm := (field_simp; ring)) (1 / h ^ 2) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
  rw [e, abs_neg, abs_of_nonneg (by positivity)]

theorem shape17 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s ((2 : ℝ) * h ^ 3 / s - (2 : ℝ) * h * s - h / s + s / h - (1 : ℝ) / (h * s)) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : ((2 : ℝ) * h ^ 3 / s - (2 : ℝ) * h * s - h / s + s / h - (1 : ℝ) / (h * s)) = -(4 * h * s) := by
    linear_combination (norm := (field_simp; ring)) ((2 * h ^ 2 + 1) / (h * s)) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
  rw [e, abs_neg, abs_of_pos (by nlinarith [mul_pos hh hs])]

theorem shape18 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s ((4 : ℝ) * h ^ 2 - (1 : ℝ) - s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : ((4 : ℝ) * h ^ 2 - (1 : ℝ) - s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) = 4 * h ^ 2 := by
    linear_combination (norm := (field_simp; ring)) (-1 / h ^ 2) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
  rw [e, abs_of_nonneg (by positivity)]

theorem shape19 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-(2 : ℝ) * h ^ 3 / s + (2 : ℝ) * h * s + h / s - s / h + (1 : ℝ) / (h * s)) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : (-(2 : ℝ) * h ^ 3 / s + (2 : ℝ) * h * s + h / s - s / h + (1 : ℝ) / (h * s)) = 4 * h * s := by
    linear_combination (norm := (field_simp; ring)) (-((2 * h ^ 2 + 1) / (h * s))) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
  rw [e, abs_of_pos (by nlinarith [mul_pos hh hs])]

theorem shape20 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (h ^ 3 / s ^ 3 + h / s - h / s ^ 3) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inl (by linear_combination (norm := (field_simp; ring)) (h / s ^ 3) * hps)

theorem shape21 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : (-h ^ 2 / s + s + (1 : ℝ) / s + (2 : ℝ) * s / h ^ 2) = 2 * s * (1 + 1 / h ^ 2) := by
    linear_combination (norm := (field_simp; ring)) (-1 / s) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
  rw [e, abs_of_pos (mul_pos (by linarith : (0:ℝ) < 2 * s) (by positivity))]

theorem shape22 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (h ^ 2 / s - s - (1 : ℝ) / s - (2 : ℝ) * s / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : (h ^ 2 / s - s - (1 : ℝ) / s - (2 : ℝ) * s / h ^ 2) = -(2 * s * (1 + 1 / h ^ 2)) := by
    linear_combination (norm := (field_simp; ring)) (1 / s) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
  rw [e, abs_neg, abs_of_pos (mul_pos (by linarith : (0:ℝ) < 2 * s) (by positivity))]

theorem shape23 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-(4 : ℝ) * h ^ 2 + (3 : ℝ) - s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : (-(4 : ℝ) * h ^ 2 + (3 : ℝ) - s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) = 4 * s ^ 2 - 2 / h ^ 2 := by
    linear_combination (norm := (field_simp; ring)) (-4 - 1 / h ^ 2) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
  rw [e]

theorem shape24 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s ((4 : ℝ) * h ^ 2 - (3 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : ((4 : ℝ) * h ^ 2 - (3 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) = -(4 * s ^ 2 - 2 / h ^ 2) := by
    linear_combination (norm := (field_simp; ring)) (4 + 1 / h ^ 2) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
  rw [e, abs_neg]

theorem shape25 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s (-(1 : ℝ) + s ^ 2 / h ^ 2 + (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination (norm := (field_simp; ring)) (-1 / h ^ 2) * hps))))

theorem shape26 {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hps : h ^ 2 + s ^ 2 = 1) :
    RFamily102 h s ((1 : ℝ) - s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) := by
  have hh' : h ≠ 0 := ne_of_gt hh
  have hs' : s ≠ 0 := ne_of_gt hs
  have e : ((1 : ℝ) - s ^ 2 / h ^ 2 - (1 : ℝ) / h ^ 2) = -(2 * s ^ 2 / h ^ 2) := by
    linear_combination (norm := (field_simp; ring)) (1 / h ^ 2) * hps
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_)))))))))))
  rw [e, abs_neg, abs_of_nonneg (by positivity)]

end KWShapesC102
