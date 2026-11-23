/-
  Packet 092 lane C — integrability of the LITERAL family-I energy `E` on the whole
  open interval, from explicit interior regularity, an explicit collar and the
  explicit weighted pole bounds supplied by lane B.

  Nothing here assumes a sign, the ground-state identity, an endpoint limit of `S`,
  membership in `Y091`, or separated block integrability.  The complete signed
  expression `KWFamilyI091.E` is dominated in absolute value by ONE finite constant
  on a finite-measure neighbourhood of the pole, is identically zero on the collar,
  and is continuous on the remaining compact interior interval.

  The only place where the weighted hypotheses are genuinely needed is the pole
  piece: `M22` carries an `s^-2` pole which is cancelled EXACTLY by `y 2 = O(s)`,
  and the kinetic weight `p = s^2` is cancelled EXACTLY by `s * |y i'| ≤ C`.
-/
import SeedData091
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWLaneC092

open Set Filter Topology MeasureTheory

/-! ### 0. Elementary interior facts. -/

theorem h2_pos {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) : (0:ℝ) < h ^ 2 := pow_pos hh.1 2

theorem one_sub_pos {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) : (0:ℝ) < 1 - h ^ 2 := by
  have h0 := hh.1; have h1 := hh.2; nlinarith

/-! ### 1. Continuity of the frozen weight and the six literal matrix entries. -/

theorem continuous_sqf : Continuous (fun h : ℝ => KWFamilyI091.sq h) := by
  simp only [KWFamilyI091.sq]
  exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))

theorem contOn_pw : ContinuousOn (fun h : ℝ => KWFamilyI091.pw h) (Ioo (0:ℝ) 1) := by
  simp only [KWFamilyI091.pw]
  exact (continuous_const.sub (continuous_pow 2)).continuousOn

theorem contOn_M00 : ContinuousOn (fun h : ℝ => KWFamilyI091.M00 h) (Ioo (0:ℝ) 1) := by
  simp only [KWFamilyI091.M00]
  refine ContinuousOn.div ?_ ?_ (fun x hx => ne_of_gt (h2_pos hx))
  · exact (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn
  · exact (continuous_pow 2).continuousOn

theorem contOn_M11 : ContinuousOn (fun h : ℝ => KWFamilyI091.M11 h) (Ioo (0:ℝ) 1) := by
  simp only [KWFamilyI091.M11]
  refine ContinuousOn.div ?_ ?_ (fun x hx => ne_of_gt (h2_pos hx))
  · exact ((continuous_const.add (continuous_const.mul (continuous_pow 2))).sub
      (continuous_const.mul (continuous_pow 4))).continuousOn
  · exact (continuous_pow 2).continuousOn

theorem contOn_M22 : ContinuousOn (fun h : ℝ => KWFamilyI091.M22 h) (Ioo (0:ℝ) 1) := by
  simp only [KWFamilyI091.M22]
  refine ContinuousOn.div ?_ ?_ ?_
  · exact ((((continuous_const.sub (continuous_const.mul (continuous_pow 2))).add
      (continuous_const.mul (continuous_pow 4))).sub
      (continuous_const.mul (continuous_pow 6)))).continuousOn
  · exact ((continuous_pow 2).mul (continuous_const.sub (continuous_pow 2))).continuousOn
  · intro x hx
    exact ne_of_gt (mul_pos (h2_pos hx) (one_sub_pos hx))

theorem contOn_M01 : ContinuousOn (fun h : ℝ => KWFamilyI091.M01 h) (Ioo (0:ℝ) 1) := by
  simp only [KWFamilyI091.M01]
  exact (continuous_const.mul continuous_id).continuousOn

theorem contOn_M02 : ContinuousOn (fun h : ℝ => KWFamilyI091.M02 h) (Ioo (0:ℝ) 1) := by
  simp only [KWFamilyI091.M02]
  refine ContinuousOn.div ?_ ?_ (fun x hx => ne_of_gt (h2_pos hx))
  · exact ((continuous_const.mul continuous_sqf).mul
      (continuous_const.add (continuous_pow 2))).continuousOn
  · exact (continuous_pow 2).continuousOn

theorem contOn_M12 : ContinuousOn (fun h : ℝ => KWFamilyI091.M12 h) (Ioo (0:ℝ) 1) := by
  simp only [KWFamilyI091.M12]
  exact ((continuous_const.mul continuous_id).mul continuous_sqf).continuousOn

/-! ### 2. Continuity of the complete signed energy on the interior. -/

theorem contOn_E {y : ℝ → (Fin 3 → ℝ)}
    (hsm : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => y t i) (Ioo (0:ℝ) 1)) :
    ContinuousOn (fun t => KWFamilyI091.E y t) (Ioo (0:ℝ) 1) := by
  have hy : ∀ i : Fin 3, ContinuousOn (fun t => y t i) (Ioo (0:ℝ) 1) :=
    fun i => (hsm i).continuousOn
  have hd : ∀ i : Fin 3, ContinuousOn (fun t => KWFamilyI091.dy y i t) (Ioo (0:ℝ) 1) := by
    intro i
    simpa [KWFamilyI091.dy] using (hsm i).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  simp only [KWFamilyI091.E]
  refine ContinuousOn.add ?_ ?_
  · exact contOn_pw.mul
      (((continuousOn_const.mul ((hd 0).pow 2)).add (continuousOn_const.mul ((hd 1).pow 2))).add
        (continuousOn_const.mul ((hd 2).pow 2)))
  · refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add
      (ContinuousOn.add ?_ ?_) ?_) ?_) ?_) ?_
    · exact contOn_M00.mul ((hy 0).pow 2)
    · exact contOn_M11.mul ((hy 1).pow 2)
    · exact contOn_M22.mul ((hy 2).pow 2)
    · exact ((continuousOn_const.mul contOn_M01).mul (hy 0)).mul (hy 1)
    · exact ((continuousOn_const.mul contOn_M02).mul (hy 0)).mul (hy 2)
    · exact ((continuousOn_const.mul contOn_M12).mul (hy 1)).mul (hy 2)

/-! ### 3. On the profile's own open collar every derivative vanishes too. -/

theorem dy_zero_of_collar {y : ℝ → (Fin 3 → ℝ)} {δ : ℝ}
    (hcol : ∀ t ∈ Ioo (0:ℝ) δ, ∀ i : Fin 3, y t i = 0)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) δ) (i : Fin 3) : KWFamilyI091.dy y i t = 0 := by
  have hev : (fun u => y u i) =ᶠ[nhds t] (fun _ => (0:ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using hcol u hu i
  simp only [KWFamilyI091.dy]
  rw [hev.deriv_eq]
  simp

/-! ### 4. The pointwise pole bound: ONE finite constant dominates the whole
signed expression on `Ioo b 1`. -/

theorem pole_pointwise {y : ℝ → (Fin 3 → ℝ)} {C b h : ℝ}
    (hC : 0 ≤ C) (hb0 : 0 < b) (hh : h ∈ Ioo b (1:ℝ))
    (hy0 : |y h 0| ≤ C) (hy1 : |y h 1| ≤ C)
    (hy2 : |y h 2| ≤ C * Real.sqrt (1 - h ^ 2))
    (hdd : ∀ i : Fin 3, Real.sqrt (1 - h ^ 2) * |KWFamilyI091.dy y i h| ≤ C) :
    |KWFamilyI091.E y h| ≤ 29 * C ^ 2 + 72 * (C ^ 2 / b ^ 2) := by
  have hbh : b < h := hh.1
  have hh0 : (0:ℝ) < h := lt_trans hb0 hbh
  have hh1 : h < 1 := hh.2
  have hh2pos : (0:ℝ) < h ^ 2 := pow_pos hh0 2
  have hb2pos : (0:ℝ) < b ^ 2 := pow_pos hb0 2
  have hb2le : b ^ 2 ≤ h ^ 2 := by nlinarith
  have hs2pos : (0:ℝ) < 1 - h ^ 2 := by nlinarith
  have hh2le1 : h ^ 2 ≤ 1 := by nlinarith
  have hh4le1 : h ^ 4 ≤ 1 := by nlinarith
  have hh6le1 : h ^ 6 ≤ 1 := by nlinarith
  have hh4nn : (0:ℝ) ≤ h ^ 4 := by positivity
  have hh6nn : (0:ℝ) ≤ h ^ 6 := by positivity
  have hSnn : (0:ℝ) ≤ Real.sqrt (1 - h ^ 2) := Real.sqrt_nonneg _
  have hSsq : Real.sqrt (1 - h ^ 2) ^ 2 = 1 - h ^ 2 := Real.sq_sqrt (le_of_lt hs2pos)
  have hSS : Real.sqrt (1 - h ^ 2) * Real.sqrt (1 - h ^ 2) = 1 - h ^ 2 := by
    rw [← pow_two]; exact hSsq
  -- the single division bound used by four of the seven terms
  have hdiv : ∀ num k : ℝ, |num| ≤ k * C ^ 2 → |num / h ^ 2| ≤ k * (C ^ 2 / b ^ 2) := by
    intro num k hn
    have hcn : (0:ℝ) ≤ k * C ^ 2 := le_trans (abs_nonneg num) hn
    rw [abs_div, abs_of_pos hh2pos, ← mul_div_assoc, div_le_div_iff hh2pos hb2pos]
    linarith [mul_nonneg (sub_nonneg.mpr hn) (le_of_lt hb2pos),
      mul_nonneg hcn (sub_nonneg.mpr hb2le)]
  -- squared coordinate bounds
  have hy0sq : y h 0 ^ 2 ≤ C ^ 2 := by
    have h1 := mul_le_mul hy0 hy0 (abs_nonneg _) hC
    rw [abs_mul_abs_self] at h1
    nlinarith [h1]
  have hy1sq : y h 1 ^ 2 ≤ C ^ 2 := by
    have h1 := mul_le_mul hy1 hy1 (abs_nonneg _) hC
    rw [abs_mul_abs_self] at h1
    nlinarith [h1]
  have hy2sq : y h 2 ^ 2 ≤ C ^ 2 * (1 - h ^ 2) := by
    have h1 := mul_le_mul hy2 hy2 (abs_nonneg _) (mul_nonneg hC hSnn)
    rw [abs_mul_abs_self] at h1
    have h2 : (C * Real.sqrt (1 - h ^ 2)) * (C * Real.sqrt (1 - h ^ 2))
        = C ^ 2 * (Real.sqrt (1 - h ^ 2) * Real.sqrt (1 - h ^ 2)) := by ring
    rw [h2, hSS] at h1
    nlinarith [h1]
  -- kinetic: the weight `p = s^2` is cancelled by the weighted derivative bound
  have hkin : ∀ i : Fin 3, (1 - h ^ 2) * (KWFamilyI091.dy y i h) ^ 2 ≤ C ^ 2 := by
    intro i
    have h1 := hdd i
    have h2 : (0:ℝ) ≤ Real.sqrt (1 - h ^ 2) * |KWFamilyI091.dy y i h| :=
      mul_nonneg hSnn (abs_nonneg _)
    have h3 := mul_le_mul h1 h1 h2 hC
    have h4 : (Real.sqrt (1 - h ^ 2) * |KWFamilyI091.dy y i h|)
            * (Real.sqrt (1 - h ^ 2) * |KWFamilyI091.dy y i h|)
        = (Real.sqrt (1 - h ^ 2) * Real.sqrt (1 - h ^ 2))
            * (|KWFamilyI091.dy y i h| * |KWFamilyI091.dy y i h|) := by ring
    rw [h4, hSS, abs_mul_abs_self] at h3
    nlinarith [h3]
  -- T1
  have hT1 : |(1 - h ^ 2) * (1 * (KWFamilyI091.dy y 0 h) ^ 2
        + 2 * (KWFamilyI091.dy y 1 h) ^ 2 + 2 * (KWFamilyI091.dy y 2 h) ^ 2)| ≤ 5 * C ^ 2 := by
    have hnn : (0:ℝ) ≤ (1 - h ^ 2) * (1 * (KWFamilyI091.dy y 0 h) ^ 2
        + 2 * (KWFamilyI091.dy y 1 h) ^ 2 + 2 * (KWFamilyI091.dy y 2 h) ^ 2) :=
      mul_nonneg (le_of_lt hs2pos) (by positivity)
    rw [abs_le]
    exact ⟨by nlinarith [sq_nonneg C], by nlinarith [hkin 0, hkin 1, hkin 2]⟩
  -- T2
  have hT2 : |KWFamilyI091.M00 h * y h 0 ^ 2| ≤ 2 * (C ^ 2 / b ^ 2) := by
    have e : KWFamilyI091.M00 h * y h 0 ^ 2 = (2 * (1 - h ^ 2) * y h 0 ^ 2) / h ^ 2 := by
      simp only [KWFamilyI091.M00]; ring
    rw [e]
    refine hdiv _ 2 ?_
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [mul_nonneg (le_of_lt hs2pos) (sq_nonneg (y h 0)), sq_nonneg C]
    · linarith [mul_nonneg (sq_nonneg h) (sq_nonneg (y h 0)), hy0sq]
  -- T3
  have hT3 : |KWFamilyI091.M11 h * y h 1 ^ 2| ≤ 16 * (C ^ 2 / b ^ 2) := by
    have e : KWFamilyI091.M11 h * y h 1 ^ 2 = ((4 + 4 * h ^ 2 - 8 * h ^ 4) * y h 1 ^ 2) / h ^ 2 := by
      simp only [KWFamilyI091.M11]; ring
    rw [e]
    refine hdiv _ 16 ?_
    have hnum : |4 + 4 * h ^ 2 - 8 * h ^ 4| ≤ 8 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg h, hh2le1, hh4le1, hh4nn]
    rw [abs_mul, abs_of_nonneg (sq_nonneg (y h 1))]
    have s1 := mul_le_mul_of_nonneg_right hnum (sq_nonneg (y h 1))
    linarith [s1, hy1sq, sq_nonneg C]
  -- T4: the `1/(1-h^2)` pole of `M22` is cancelled EXACTLY by `y 2 = O(s)`
  have hT4 : |KWFamilyI091.M22 h * y h 2 ^ 2| ≤ 38 * (C ^ 2 / b ^ 2) := by
    have hden : (0:ℝ) < h ^ 2 * (1 - h ^ 2) := mul_pos hh2pos hs2pos
    have e : KWFamilyI091.M22 h * y h 2 ^ 2
        = ((8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) * y h 2 ^ 2) / (h ^ 2 * (1 - h ^ 2)) := by
      simp only [KWFamilyI091.M22]; ring
    have hnum : |8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6| ≤ 38 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg h, hh2le1, hh4le1, hh4nn, hh6le1, hh6nn]
    have hNy : |(8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) * y h 2 ^ 2|
        ≤ 38 * (C ^ 2 * (1 - h ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (y h 2))]
      exact mul_le_mul hnum hy2sq (sq_nonneg _) (by norm_num)
    rw [e, abs_div, abs_of_pos hden, ← mul_div_assoc, div_le_div_iff hden hb2pos]
    linarith [mul_nonneg (sub_nonneg.mpr hNy) (le_of_lt hb2pos),
      mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 38)
        (mul_nonneg (sq_nonneg C) (le_of_lt hs2pos))) (sub_nonneg.mpr hb2le)]
  -- T5
  have hT5 : |2 * KWFamilyI091.M01 h * y h 0 * y h 1| ≤ 8 * C ^ 2 := by
    have e : 2 * KWFamilyI091.M01 h * y h 0 * y h 1 = (-8 * h) * (y h 0 * y h 1) := by
      simp only [KWFamilyI091.M01]; ring
    rw [e, abs_mul]
    have a1 : |(-8 : ℝ) * h| ≤ 8 := by
      rw [abs_mul, abs_of_pos hh0, abs_of_nonpos (by norm_num : (-8:ℝ) ≤ 0)]
      linarith
    have a2 : |y h 0 * y h 1| ≤ C * C := by
      rw [abs_mul]; exact mul_le_mul hy0 hy1 (abs_nonneg _) hC
    have a3 : (0:ℝ) ≤ |y h 0 * y h 1| := abs_nonneg _
    linarith [mul_le_mul_of_nonneg_right a1 a3, a2]
  -- T6
  have hT6 : |2 * KWFamilyI091.M02 h * y h 0 * y h 2| ≤ 16 * (C ^ 2 / b ^ 2) := by
    have e : 2 * KWFamilyI091.M02 h * y h 0 * y h 2
        = (((-8) * Real.sqrt (1 - h ^ 2) * (1 + h ^ 2)) * (y h 0 * y h 2)) / h ^ 2 := by
      simp only [KWFamilyI091.M02, KWFamilyI091.sq]; ring
    rw [e]
    refine hdiv _ 16 ?_
    have hp : |y h 0 * y h 2| ≤ C * (C * Real.sqrt (1 - h ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul hy0 hy2 (abs_nonneg _) hC
    have hpnn : (0:ℝ) ≤ |y h 0 * y h 2| := abs_nonneg _
    have hfac : |(-8 : ℝ) * Real.sqrt (1 - h ^ 2) * (1 + h ^ 2)|
        = 8 * Real.sqrt (1 - h ^ 2) * (1 + h ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hSnn,
        abs_of_pos (show (0:ℝ) < 1 + h ^ 2 by positivity),
        abs_of_nonpos (by norm_num : (-8:ℝ) ≤ 0)]
      ring
    have hfnn : (0:ℝ) ≤ 8 * Real.sqrt (1 - h ^ 2) * (1 + h ^ 2) := by positivity
    rw [abs_mul, hfac]
    have s1 := mul_le_mul_of_nonneg_left hp hfnn
    have s2 : 8 * Real.sqrt (1 - h ^ 2) * (1 + h ^ 2) * (C * (C * Real.sqrt (1 - h ^ 2)))
        = 8 * C ^ 2 * (1 + h ^ 2) * (Real.sqrt (1 - h ^ 2) * Real.sqrt (1 - h ^ 2)) := by ring
    rw [s2, hSS] at s1
    linarith [s1, mul_nonneg (sq_nonneg C) (show (0:ℝ) ≤ 1 + h ^ 4 by positivity)]
  -- T7
  have hT7 : |2 * KWFamilyI091.M12 h * y h 1 * y h 2| ≤ 16 * C ^ 2 := by
    have e : 2 * KWFamilyI091.M12 h * y h 1 * y h 2
        = ((-16) * h * Real.sqrt (1 - h ^ 2)) * (y h 1 * y h 2) := by
      simp only [KWFamilyI091.M12, KWFamilyI091.sq]; ring
    rw [e]
    have hp : |y h 1 * y h 2| ≤ C * (C * Real.sqrt (1 - h ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul hy1 hy2 (abs_nonneg _) hC
    have hfac : |(-16 : ℝ) * h * Real.sqrt (1 - h ^ 2)| = 16 * h * Real.sqrt (1 - h ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos hh0, abs_of_nonneg hSnn,
        abs_of_nonpos (by norm_num : (-16:ℝ) ≤ 0)]
      ring
    have hfnn : (0:ℝ) ≤ 16 * h * Real.sqrt (1 - h ^ 2) := by
      have := hh0.le
      positivity
    rw [abs_mul, hfac]
    have s1 := mul_le_mul_of_nonneg_left hp hfnn
    have s2 : 16 * h * Real.sqrt (1 - h ^ 2) * (C * (C * Real.sqrt (1 - h ^ 2)))
        = 16 * C ^ 2 * h * (Real.sqrt (1 - h ^ 2) * Real.sqrt (1 - h ^ 2)) := by ring
    rw [s2, hSS] at s1
    have hq : (0:ℝ) ≤ 1 - h + h ^ 3 := by nlinarith
    linarith [s1, mul_nonneg (sq_nonneg C) hq]
  -- assemble
  obtain ⟨l1, u1⟩ := abs_le.mp hT1
  obtain ⟨l2, u2⟩ := abs_le.mp hT2
  obtain ⟨l3, u3⟩ := abs_le.mp hT3
  obtain ⟨l4, u4⟩ := abs_le.mp hT4
  obtain ⟨l5, u5⟩ := abs_le.mp hT5
  obtain ⟨l6, u6⟩ := abs_le.mp hT6
  obtain ⟨l7, u7⟩ := abs_le.mp hT7
  simp only [KWFamilyI091.E, KWFamilyI091.pw]
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-! ### 5. The lane-C target. -/

theorem blockIntegrable092 {y : ℝ → (Fin 3 → ℝ)} {δ C ρ : ℝ}
    (hsm : ∀ i : Fin 3, ContDiffOn ℝ 1 (fun t => y t i) (Set.Ioo (0:ℝ) 1))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcol : ∀ t ∈ Set.Ioo (0:ℝ) δ, ∀ i : Fin 3, y t i = 0)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hb : ∀ h ∈ Set.Ioo ρ (1:ℝ),
        |y h 0| ≤ C ∧ |y h 1| ≤ C ∧ |y h 2| ≤ C * Real.sqrt (1 - h ^ 2) ∧
        ∀ i : Fin 3, Real.sqrt (1 - h ^ 2) * |KWFamilyI091.dy y i h| ≤ C) :
    MeasureTheory.IntegrableOn (fun t => KWFamilyI091.E y t) (Set.Ioo (0:ℝ) 1)
      MeasureTheory.volume := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = δ / 2 := ⟨δ / 2, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ b : ℝ, b = max ρ a := ⟨max ρ a, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  have haδ : a < δ := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  have hab : a ≤ b := by rw [hbd]; exact le_max_right _ _
  have hρb : ρ ≤ b := by rw [hbd]; exact le_max_left _ _
  have hb1 : b < 1 := by rw [hbd]; exact max_lt hρ1 ha1
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hsplit : Set.Ioo (0:ℝ) 1 = (Set.Ioo (0:ℝ) a ∪ Set.Icc a b) ∪ Set.Ioo b 1 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro ⟨hx0, hx1⟩
      rcases lt_or_le x a with hxa | hxa
      · exact Or.inl (Or.inl ⟨hx0, hxa⟩)
      · rcases le_or_lt x b with hxb | hxb
        · exact Or.inl (Or.inr ⟨hxa, hxb⟩)
        · exact Or.inr ⟨hxb, hx1⟩
    · rintro ((⟨k1, k2⟩ | ⟨k1, k2⟩) | ⟨k1, k2⟩)
      · exact ⟨k1, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, k2⟩
  rw [hsplit]
  refine MeasureTheory.IntegrableOn.union (MeasureTheory.IntegrableOn.union ?_ ?_) ?_
  · -- collar piece: the whole signed expression is identically zero
    have hzero : Set.EqOn (fun _ : ℝ => (0:ℝ)) (fun t => KWFamilyI091.E y t) (Set.Ioo (0:ℝ) a) := by
      intro t ht
      have ht' : t ∈ Set.Ioo (0:ℝ) δ := ⟨ht.1, lt_trans ht.2 haδ⟩
      simp only [KWFamilyI091.E, hcol t ht' 0, hcol t ht' 1, hcol t ht' 2,
        dy_zero_of_collar hcol ht' 0, dy_zero_of_collar hcol ht' 1,
        dy_zero_of_collar hcol ht' 2]
      ring
    exact MeasureTheory.integrableOn_zero.congr_fun hzero measurableSet_Ioo
  · -- compact interior piece
    have hsub : Set.Icc a b ⊆ Set.Ioo (0:ℝ) 1 := fun x hx =>
      ⟨lt_of_lt_of_le ha0 hx.1, lt_of_le_of_lt hx.2 hb1⟩
    exact ((contOn_E hsm).mono hsub).integrableOn_compact isCompact_Icc
  · -- pole piece: one finite bound on a finite-measure interval
    have hsub : Set.Ioo b (1:ℝ) ⊆ Set.Ioo (0:ℝ) 1 := fun x hx => ⟨lt_trans hb0 hx.1, hx.2⟩
    have hsubρ : Set.Ioo b (1:ℝ) ⊆ Set.Ioo ρ 1 := fun x hx => ⟨lt_of_le_of_lt hρb hx.1, hx.2⟩
    have hmeas : AEStronglyMeasurable (fun t => KWFamilyI091.E y t)
        (volume.restrict (Set.Ioo b (1:ℝ))) :=
      ((contOn_E hsm).mono hsub).aestronglyMeasurable measurableSet_Ioo
    have hfin : volume (Set.Ioo b (1:ℝ)) ≠ ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hfinlt : volume (Set.Ioo b (1:ℝ)) < ⊤ := lt_top_iff_ne_top.mpr hfin
    have hconst : MeasureTheory.IntegrableOn
        (fun _ : ℝ => 29 * C ^ 2 + 72 * (C ^ 2 / b ^ 2)) (Set.Ioo b (1:ℝ)) volume := by
      exact MeasureTheory.integrableOn_const.mpr (Or.inr hfinlt)
    refine MeasureTheory.Integrable.mono' hconst hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with h hh
    rw [Real.norm_eq_abs]
    obtain ⟨p0, p1, p2, p3⟩ := hb h (hsubρ hh)
    exact pole_pointwise hC hb0 hh p0 p1 p2 p3

end KWLaneC092
