import ScalarBoxBackground
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set KWCoordinateLaplacian KWMinimumTarget KWDataExist212 KWBarrier437 KWEJoin467 KWRLap453
open scoped ContDiff
namespace KWBoxLinear

noncomputable def V (p : Point) : ℝ := 2 * coefficient p * Real.exp (-2*scal p)
noncomputable def source (p : Point) (s : ℝ) : ℝ := V p*s + coefficient p*Real.exp (-2*s)

theorem potential_nonneg (p : Point) : 0 ≤ V p := by
  unfold V
  rw [coefficient_eq]
  positivity

theorem potential_smooth : ContDiffOn ℝ ∞ V scalarHalfSpace :=
  (contDiffOn_const.mul coefficient_smooth).mul
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul floor_contDiffOn))

theorem source_reg {K : Set Point} (hK : K ⊆ scalarHalfSpace) {u : Point → ℝ}
    (hu : ContDiffOn ℝ 1 u K) : ContDiffOn ℝ 1 (fun p => source p (u p)) K :=
  (((potential_smooth.mono hK).of_le (by norm_num)).mul hu).add
    (((coefficient_smooth.mono hK).of_le (by norm_num)).mul
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hu)))

theorem source_cont {K : Set Point} (hK : K ⊆ scalarHalfSpace) {u : Point → ℝ}
    (hu : ContinuousOn u K) : ContinuousOn (fun p => source p (u p)) K :=
  (((potential_smooth.continuousOn.mono hK).mul hu)).add
    ((coefficient_smooth.continuousOn.mono hK).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hu)))

theorem exp_gap : Real.exp (-2*Real.log (4/3)) = (9/16 : ℝ) := by
  rw [show -2*Real.log (4/3) = -(Real.log (4/3)+Real.log (4/3)) by ring,
    Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num : 0 < (4/3:ℝ))]
  norm_num

theorem slope_bounds {p : Point} (hp : p ∈ scalarHalfSpace) {s : ℝ}
    (hs : s ∈ Icc (scal p) (upper p)) :
    0 ≤ V p-2*coefficient p*Real.exp (-2*s) ∧
    V p-2*coefficient p*Real.exp (-2*s) ≤ (7/16)*V p := by
  have hQ : 0 ≤ 2*coefficient p := by rw [coefficient_eq]; positivity
  have hhi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -2*s ≤ -2*scal p by linarith [hs.1])) hQ
  have he := Real.exp_le_exp.mpr (show -2*scal p + -2*Real.log (4/3) ≤ -2*s by linarith [hs.2,(upper_bounds p hp).2])
  rw [Real.exp_add,exp_gap] at he
  have hlo := mul_le_mul_of_nonneg_left he hQ
  unfold V
  constructor <;> linarith

theorem source_pair {p : Point} (hp : p ∈ scalarHalfSpace) {a b : ℝ}
    (ha : scal p ≤ a) (hab : a ≤ b) (hb : b ≤ upper p) :
    0 ≤ source p b-source p a ∧ source p b-source p a ≤ (7/16)*V p*(b-a) := by
  rcases hab.eq_or_lt with e | h
  · subst b; simp
  let d := fun s : ℝ => V p-2*coefficient p*Real.exp (-2*s)
  have der (s : ℝ) : HasDerivAt (source p) (d s) s := by
    convert ((hasDerivAt_id s).const_mul (V p)).add
      ((((hasDerivAt_id s).const_mul (-2)).exp).const_mul (coefficient p)) using 1
    simp [source,d,Function.comp_def]
    ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (source p) d h
    ((fun x => (der x).continuousAt : ∀ x, ContinuousAt (source p) x) |> continuous_iff_continuousAt.mpr |>.continuousOn)
    (fun x _ => der x)
  have e := (eq_div_iff (sub_pos.mpr h).ne').mp he
  have hs := slope_bounds hp ⟨ha.trans hc.1.le,hc.2.le.trans hb⟩
  change 0 ≤ d c ∧ d c ≤ _ at hs
  rw [← e]
  exact ⟨mul_nonneg hs.1 (sub_nonneg.mpr h.le),mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.mpr h.le)⟩

theorem source_dist {p : Point} (hp : p ∈ scalarHalfSpace) {a b : ℝ}
    (ha : a ∈ Icc (scal p) (upper p)) (hb : b ∈ Icc (scal p) (upper p)) :
    |source p a-source p b| ≤ (7/16)*V p*|a-b| := by
  rcases le_total b a with h|h
  · obtain ⟨hm,he⟩ := source_pair hp hb.1 h ha.2
    rwa [abs_of_nonneg hm,abs_of_nonneg (sub_nonneg.mpr h)]
  · obtain ⟨hm,he⟩ := source_pair hp ha.1 h hb.2
    rwa [abs_sub_comm (source p a),abs_sub_comm a,abs_of_nonneg hm,abs_of_nonneg (sub_nonneg.mpr h)]

end KWBoxLinear
