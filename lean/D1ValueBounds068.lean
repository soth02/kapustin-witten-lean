/-
Packet 068, helper lane B.

Value and first-order rate bounds for the actual 48-vector `w067 zeta t` of a profile in the
written smooth complex pole domain `D1Spec066`, near the pole `t -> 1^-`.

Everything is read off from ACCEPTED objects:

  * `KWPole066.d1_endpoint_project066` supplies the endpoint `x` with `project054 0 x = x`
    and the convergence `realify066 (zeta t) -> x`;
  * clause 3 of `D1Spec066` supplies the smooth Cartesian chart `F` at the pole, whose
    differentiability at `(0,0)` gives the FIRST-ORDER rate
    `|| F p - F (0,0) || <= M * || p ||`;
  * `KWGlobal067.meridian067` identifies `F (sCurve061 t, 0) = zeta t` on the interior radius.

Combining these, `w067 zeta t` stays within `M * sCurve061 t` of `realify066 (F (0,0))`
coordinatewise; uniqueness of limits identifies that vector with the accepted endpoint `x`,
so the `k = 1` and `k = 2` projections of `x` vanish and the corresponding projections of
`w067 zeta t` are `O(sCurve061 t)`.

No sector decay, no energy limit, no endpoint height smoothness and no second-order
(parity / Taylor) information is used anywhere.
-/
import D1CompactAdmission067

set_option autoImplicit false

namespace KWGlobal068

open Filter Topology
open KWPole066 KWGlobal067 KWProjector054 KWDensity055 KWCompact061

/-! ### 1. Slot bound for the accepted concatenation. -/

/-- A uniform coordinatewise bound on the two halves transfers to the concatenation. -/
theorem cat055_sub_abs_b068 (u v u' v' : Fin 24 → ℝ) (B : ℝ)
    (hu : ∀ i : Fin 24, |u i - u' i| ≤ B) (hv : ∀ i : Fin 24, |v i - v' i| ≤ B) (j : Fin 48) :
    |cat055 u v j - cat055 u' v' j| ≤ B := by
  fin_cases j
  exacts [hu 0, hu 1, hu 2, hu 3, hu 4, hu 5, hu 6, hu 7, hu 8, hu 9, hu 10, hu 11,
    hu 12, hu 13, hu 14, hu 15, hu 16, hu 17, hu 18, hu 19, hu 20, hu 21, hu 22, hu 23,
    hv 0, hv 1, hv 2, hv 3, hv 4, hv 5, hv 6, hv 7, hv 8, hv 9, hv 10, hv 11,
    hv 12, hv 13, hv 14, hv 15, hv 16, hv 17, hv 18, hv 19, hv 20, hv 21, hv 22, hv 23]

/-! ### 2. Elementary projector facts (additivity and the sup bound). -/

/-- The literal projectors are additive on differences. -/
theorem project054_sub_b068 (k : Fin 3) (a b : Fin 48 → ℝ) (i : Fin 48) :
    project054 k (fun j => a j - b j) i = project054 k a i - project054 k b i := by
  simp only [project054]
  split_ifs <;> ring

/-- `sgn054` is a sign. -/
theorem sgn054_cases_b068 (i : Fin 48) : sgn054 i = 1 ∨ sgn054 i = -1 := by
  simp only [sgn054]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For `k = 1, 2` the projector does not increase the coordinate sup bound. -/
theorem project054_abs_le_b068 (k : Fin 3) (hk : k = 1 ∨ k = 2) (d : Fin 48 → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hd : ∀ j : Fin 48, |d j| ≤ B) (i : Fin 48) :
    |project054 k d i| ≤ B := by
  rcases hk with rfl | rfl
  · rw [project054_one]
    split_ifs with hp
    · simpa using hB
    · exact hd i
  · rw [project054_two]
    split_ifs with hp
    · obtain ⟨h1a, h1b⟩ := abs_le.1 (hd i)
      obtain ⟨h2a, h2b⟩ := abs_le.1 (hd (partner054 i))
      rcases sgn054_cases_b068 i with hs | hs
      · rw [hs, abs_le]
        constructor <;> linarith
      · rw [hs, abs_le]
        constructor <;> linarith
    · simpa using hB

/-! ### 3. Elementary facts about the accepted curve `sCurve061`. -/

theorem sCurve061_nonneg_b068 (t : ℝ) : 0 ≤ sCurve061 t := Real.sqrt_nonneg _

theorem sCurve061_le_one_b068 (t : ℝ) : sCurve061 t ≤ 1 := by
  have h : Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  simpa using h

theorem sCurve061_tendsto_b068 :
    Tendsto (fun t : ℝ => sCurve061 t) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  have hc : Continuous fun t : ℝ => Real.sqrt (1 - t ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have h1 := (hc.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
  simpa using h1

/-! ### 4. The primary target of lane B. -/

/-- LANE B TARGET.  Near the pole the actual 48-vector of a `D1Spec066` profile is bounded,
and its `k = 1` and `k = 2` projections are `O(sCurve061 t)`.  Only membership in the written
domain is assumed. -/
theorem value_bounds068 (zeta : ℝ → Fin 24 → ℂ) (hzeta : KWPole066.D1Spec066 zeta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      (∀ i : Fin 48, |KWGlobal067.w067 zeta t i| ≤ C) ∧
      (∀ k : Fin 3, (k = 1 ∨ k = 2) → ∀ i : Fin 48,
        |KWProjector054.project054 k (KWGlobal067.w067 zeta t) i| ≤ C * KWCompact061.sCurve061 t) := by
  obtain ⟨x, hxP, hxT⟩ := KWPole066.d1_endpoint_project066 zeta hzeta
  obtain ⟨-, -, ε, F, hε, hF, hrec⟩ := hzeta
  have hw : ∀ t : ℝ, w067 zeta t = realify066 (zeta t) := fun t => w067_realify067 zeta t
  -- first-order rate of the smooth chart at the pole
  have hdiff : DifferentiableAt ℝ F (0, 0) := hF.differentiableAt (by exact_mod_cast le_top)
  obtain ⟨M, hMpos, hMw⟩ := (hdiff.hasFDerivAt.isBigO_sub).exists_pos
  have hMb := hMw.bound
  have hpT : Tendsto (fun t : ℝ => ((sCurve061 t, (0 : ℝ)) : ℝ × ℝ))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds ((0 : ℝ), (0 : ℝ))) :=
    sCurve061_tendsto_b068.prodMk_nhds tendsto_const_nhds
  have hstep1 := hpT.eventually hMb
  have hnormp : ∀ t : ℝ,
      ‖((sCurve061 t, (0 : ℝ)) : ℝ × ℝ) - ((0 : ℝ), (0 : ℝ))‖ ≤ sCurve061 t := by
    intro t
    have h0 : ((sCurve061 t, (0 : ℝ)) : ℝ × ℝ) - ((0 : ℝ), (0 : ℝ)) = (sCurve061 t, (0 : ℝ)) := by
      simp
    rw [h0, Prod.norm_def]
    simp [Real.norm_eq_abs, abs_of_nonneg (sCurve061_nonneg_b068 t), sCurve061_nonneg_b068 t]
  have hlt1 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), t < 1 := self_mem_nhdsWithin
  have hgt0 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), (0 : ℝ) < t :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hsε : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), sCurve061 t < ε :=
    sCurve061_tendsto_b068.eventually_lt_const hε
  -- the coordinatewise first-order estimate against the chart pole value
  have hdAll : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1),
      ∀ j : Fin 48, |realify066 (zeta t) j - realify066 (F (0, 0)) j| ≤ M * sCurve061 t := by
    filter_upwards [hstep1, hlt1, hgt0, hsε] with t hb ht1 ht0 htε
    have hmer : F (sCurve061 t, 0) = zeta t := meridian067 zeta ε F hrec ⟨ht0, ht1⟩ htε
    have hbound : ‖zeta t - F (0, 0)‖ ≤ M * sCurve061 t := by
      calc ‖zeta t - F (0, 0)‖ = ‖F (sCurve061 t, 0) - F (0, 0)‖ := by rw [hmer]
        _ ≤ M * ‖((sCurve061 t, (0 : ℝ)) : ℝ × ℝ) - ((0 : ℝ), (0 : ℝ))‖ := hb
        _ ≤ M * sCurve061 t := mul_le_mul_of_nonneg_left (hnormp t) hMpos.le
    have hpi : ∀ i : Fin 24, ‖zeta t i - F (0, 0) i‖ ≤ M * sCurve061 t := by
      intro i
      have h2 : ‖(zeta t - F (0, 0)) i‖ ≤ ‖zeta t - F (0, 0)‖ := norm_le_pi_norm _ i
      have h3 : (zeta t - F (0, 0)) i = zeta t i - F (0, 0) i := rfl
      rw [h3] at h2
      exact h2.trans hbound
    have hre : ∀ i : Fin 24,
        |re066 (zeta t) i - re066 (F (0, 0)) i| ≤ M * sCurve061 t := by
      intro i
      have h1 : |(zeta t i - F (0, 0) i).re| ≤ ‖zeta t i - F (0, 0) i‖ := Complex.abs_re_le_norm _
      have h4 : (zeta t i - F (0, 0) i).re = re066 (zeta t) i - re066 (F (0, 0)) i := rfl
      rw [h4] at h1
      exact h1.trans (hpi i)
    have him : ∀ i : Fin 24,
        |im066 (zeta t) i - im066 (F (0, 0)) i| ≤ M * sCurve061 t := by
      intro i
      have h1 : |(zeta t i - F (0, 0) i).im| ≤ ‖zeta t i - F (0, 0) i‖ := Complex.abs_im_le_norm _
      have h4 : (zeta t i - F (0, 0) i).im = im066 (zeta t) i - im066 (F (0, 0)) i := rfl
      rw [h4] at h1
      exact h1.trans (hpi i)
    intro j
    exact cat055_sub_abs_b068 _ _ _ _ _ hre him j
  -- the profile converges to the chart pole value, hence the accepted endpoint IS that value
  have hMs : Tendsto (fun t : ℝ => M * sCurve061 t) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    have h := sCurve061_tendsto_b068.const_mul M
    simpa using h
  have hMsneg : Tendsto (fun t : ℝ => -(M * sCurve061 t))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    have h := hMs.neg
    simpa using h
  have hTend0 : Tendsto (fun t => realify066 (zeta t)) (nhdsWithin (1 : ℝ) (Set.Iio 1))
      (nhds (realify066 (F (0, 0)))) := by
    rw [tendsto_pi_nhds]
    intro j
    have key : Tendsto (fun t => realify066 (zeta t) j - realify066 (F (0, 0)) j)
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hMsneg hMs ?_ ?_
      · filter_upwards [hdAll] with t htt using (abs_le.1 (htt j)).1
      · filter_upwards [hdAll] with t htt using (abs_le.1 (htt j)).2
    have h := key.add (tendsto_const_nhds (x := realify066 (F (0, 0)) j)
      (f := nhdsWithin (1 : ℝ) (Set.Iio 1)))
    simpa using h
  have hxeq : x = realify066 (F (0, 0)) := tendsto_nhds_unique hxT hTend0
  have hPk : ∀ k : Fin 3, (k = 1 ∨ k = 2) → ∀ i : Fin 48,
      project054 k (realify066 (F (0, 0))) i = 0 := by
    intro k hk i
    rw [← hxeq]
    rcases hk with rfl | rfl
    · have h := project054_orth_one_zero x i
      rwa [hxP] at h
    · have h := project054_orth_two_zero x i
      rwa [hxP] at h
  -- the constant
  set S : ℝ := ∑ j : Fin 48, |realify066 (F (0, 0)) j| with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨S + M, by linarith [hMpos], ?_⟩
  filter_upwards [hdAll] with t hdt
  have hMst : M * sCurve061 t ≤ M := by
    calc M * sCurve061 t ≤ M * 1 := mul_le_mul_of_nonneg_left (sCurve061_le_one_b068 t) hMpos.le
      _ = M := mul_one M
  have hMstnn : 0 ≤ M * sCurve061 t :=
    mul_nonneg hMpos.le (sCurve061_nonneg_b068 t)
  constructor
  · intro i
    rw [hw t]
    have h1 := hdt i
    have h2 : |realify066 (F (0, 0)) i| ≤ S :=
      Finset.single_le_sum (f := fun j : Fin 48 => |realify066 (F (0, 0)) j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hz := abs_sub_abs_le_abs_sub (realify066 (zeta t) i) (realify066 (F (0, 0)) i)
    linarith
  · intro k hk i
    rw [hw t]
    have hlin := project054_sub_b068 k (realify066 (zeta t)) (realify066 (F (0, 0))) i
    rw [hPk k hk i, sub_zero] at hlin
    rw [← hlin]
    have hb := project054_abs_le_b068 k hk
      (fun j => realify066 (zeta t) j - realify066 (F (0, 0)) j) (M * sCurve061 t) hMstnn
      (fun j => hdt j) i
    refine hb.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sCurve061_nonneg_b068 t)

end KWGlobal068

#print axioms KWGlobal068.value_bounds068
