import Input2InteriorGraphApproximation067
import CommDomain371
import LeibAction364
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff
namespace Input2SupportedGraphApproximation151

/-- The bounded real multiplier `f ↦ c • f` on the ambient carrier (accepted371 membership). -/
noncomputable def mulLp (c : X3 → ℝ) (hc : Continuous c) (C : ℝ)
    (hC : ∀ x, |c x| ≤ C) (f : Carrier muX) : Carrier muX :=
  (KWCommDomain371.bounded_smul_memLp c hc C hC f).toLp _

theorem mulLp_ae (c : X3 → ℝ) (hc : Continuous c) (C : ℝ)
    (hC : ∀ x, |c x| ≤ C) (f : Carrier muX) :
    ((mulLp c hc C hC f : Carrier muX) : X3 → CValue) =ᵐ[muX]
      fun x => ((c x : ℝ) : ℂ) • (f : X3 → CValue) x :=
  MemLp.coeFn_toLp _

theorem mulLp_dist (c : X3 → ℝ) (hc : Continuous c) (C : ℝ)
    (hC : ∀ x, |c x| ≤ C) (f g : Carrier muX) :
    ‖mulLp c hc C hC f - mulLp c hc C hC g‖ ≤ C * ‖f - g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (mulLp c hc C hC f) (mulLp c hc C hC g),
    Lp.coeFn_sub f g, mulLp_ae c hc C hC f, mulLp_ae c hc C hC g] with x h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, ← smul_sub, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem mulLp_tendsto (c : X3 → ℝ) (hc : Continuous c) (C : ℝ)
    (hC : ∀ x, |c x| ≤ C) {F : ℕ → Carrier muX} {f : Carrier muX}
    (h : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun n => mulLp c hc C hC (F n)) atTop (𝓝 (mulLp c hc C hC f)) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hL : LipschitzWith (Real.toNNReal C) (mulLp c hc C hC) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C hC0]
    exact mulLp_dist c hc C hC f g
  exact (hL.continuous.tendsto f).comp h

theorem coeFn_sum3 (g : Fin 3 → Carrier muX) :
    ((∑ j, g j : Carrier muX) : X3 → CValue) =ᵐ[muX]
      fun x => ∑ j, (g j : X3 → CValue) x := by
  filter_upwards [Lp.coeFn_add (g 0 + g 1) (g 2), Lp.coeFn_add (g 0) (g 1)] with x h1 h2
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h1, Pi.add_apply, h2, Pi.add_apply]

/-- The commutator term `f ↦ ∑ⱼ (∂ⱼ chi) • principal j f` on the ambient carrier. -/
noncomputable def comm (chi : X3 → ℝ)
    (hdc : ∀ j : Fin 3, Continuous fun x => fderiv ℝ chi x (Pi.single j 1)) (C : ℝ)
    (hCd : ∀ j : Fin 3, ∀ x, |fderiv ℝ chi x (Pi.single j 1)| ≤ C)
    (f : Carrier muX) : Carrier muX :=
  ∑ j : Fin 3, mulLp (fun x => fderiv ℝ chi x (Pi.single j 1)) (hdc j) C (hCd j)
    ((KWCommDomain371.principalCLM j).compLpL 2 muX f)

theorem comm_ae (chi : X3 → ℝ)
    (hdc : ∀ j : Fin 3, Continuous fun x => fderiv ℝ chi x (Pi.single j 1)) (C : ℝ)
    (hCd : ∀ j : Fin 3, ∀ x, |fderiv ℝ chi x (Pi.single j 1)| ≤ C)
    (f : Carrier muX) :
    ((comm chi hdc C hCd f : Carrier muX) : X3 → CValue) =ᵐ[muX]
      fun x => ∑ j : Fin 3, ((fderiv ℝ chi x (Pi.single j 1) : ℝ) : ℂ) •
        KWPairPrincipal314.principal j ((f : X3 → CValue) x) := by
  filter_upwards [coeFn_sum3 (fun j => mulLp (fun x => fderiv ℝ chi x (Pi.single j 1))
      (hdc j) C (hCd j) ((KWCommDomain371.principalCLM j).compLpL 2 muX f)),
    ae_all_iff.2 fun j : Fin 3 => mulLp_ae (fun x => fderiv ℝ chi x (Pi.single j 1))
      (hdc j) C (hCd j) ((KWCommDomain371.principalCLM j).compLpL 2 muX f),
    ae_all_iff.2 fun j : Fin 3 => (KWCommDomain371.principalCLM j).coeFn_compLpL f]
    with x h1 h2 h3
  rw [comm, h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2 j, h3 j]
  try rfl

theorem comm_tendsto (chi : X3 → ℝ)
    (hdc : ∀ j : Fin 3, Continuous fun x => fderiv ℝ chi x (Pi.single j 1)) (C : ℝ)
    (hCd : ∀ j : Fin 3, ∀ x, |fderiv ℝ chi x (Pi.single j 1)| ≤ C)
    {F : ℕ → Carrier muX} {f : Carrier muX} (h : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun n => comm chi hdc C hCd (F n)) atTop (𝓝 (comm chi hdc C hCd f)) := by
  unfold comm
  exact tendsto_finset_sum _ fun j _ => mulLp_tendsto _ (hdc j) C (hCd j)
    ((((KWCommDomain371.principalCLM j).compLpL 2 muX).continuous.tendsto f).comp h)

/-- A smooth compactly supported cutoff and its first partials are uniformly bounded. -/
theorem cutoff_bounds (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi) (hc : HasCompactSupport chi) :
    ∃ C : ℝ, ∀ x, |chi x| ≤ C ∧ ∀ j : Fin 3, |fderiv ℝ chi x (Pi.single j 1)| ≤ C := by
  obtain ⟨C0, hC0⟩ := hchi.continuous.bounded_above_of_compact_support hc
  have hd : ∀ j : Fin 3, ∃ Cj : ℝ, ∀ x, ‖fderiv ℝ chi x (Pi.single j 1)‖ ≤ Cj := by
    intro j
    have hcont : Continuous (fun x => fderiv ℝ chi x (Pi.single j 1)) :=
      (hchi.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x => fderiv ℝ chi x (Pi.single j 1)) :=
      (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : X3 →L[ℝ] ℝ => L (Pi.single j 1)) (by simp)
    exact hcont.bounded_above_of_compact_support hcs
  choose Cd hCd using hd
  refine ⟨max C0 (∑ j, |Cd j|), fun x => ⟨?_, fun j => ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hC0 x).trans (le_max_left _ _)
  · rw [← Real.norm_eq_abs]
    exact ((hCd j x).trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun i => |Cd i|) (fun i _ => abs_nonneg (Cd i))
        (Finset.mem_univ j)).trans (le_max_right _ _))

/-- The value law of the accepted test embedding. -/
theorem testEquiv_ae (w : KWHx612.testSpace) :
    ((KWHx644.testEquiv w : Carrier muX) : X3 → CValue) =ᵐ[muX] w.val := by
  rw [KWHx644.testEquiv_val]
  exact KWHx612.q_rep w.val w.property

theorem supported_graph_approximation
    (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
    (K : Set X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : X3 | 0 < x 2})
    (hu : ∀ᵐ x ∂muX, x ∉ K →
      ((u : Carrier muX) : X3 → CValue) x = 0)
    (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi)
    (hc : HasCompactSupport chi)
    (hpos : tsupport chi ⊆ {x : X3 | 0 < x 2})
    (hone : ∀ x ∈ K, chi x = 1) :
    ∃ v : ℕ → KWHx612.testSpace,
      (∀ n, tsupport ((v n).val) ⊆ tsupport chi) ∧
      Tendsto (fun n => (KWHx644.testEquiv (v n) : Carrier muX))
        atTop (𝓝 (u : Carrier muX)) ∧
      Tendsto (fun n => KWHx644.T_d d hs (KWHx644.testEquiv (v n)))
        atTop (𝓝 (LinearPMap.adjoint (KWHx644.T_d d hs) u)) := by
  classical
  obtain ⟨⟨t, ht1, ht2⟩, -⟩ :=
    Input2InteriorGraphApproximation067.compact_interior_graph_approximation
      d hs u K hK hKpos hu
  obtain ⟨C, hC⟩ := cutoff_bounds chi hchi hc
  have hCchi : ∀ x, |chi x| ≤ C := fun x => (hC x).1
  have hCd : ∀ j : Fin 3, ∀ x, |fderiv ℝ chi x (Pi.single j 1)| ≤ C :=
    fun j x => (hC x).2 j
  have hdc : ∀ j : Fin 3, Continuous fun x => fderiv ℝ chi x (Pi.single j 1) := fun j =>
    (hchi.continuous_fderiv (by simp)).clm_apply continuous_const
  -- the actual test representatives of the accepted546 sequence
  let b : ℕ → KWHx612.testSpace := fun n =>
    KWHx644.testEquiv.symm ⟨(t n : Carrier muX), (t n).property⟩
  have hbt : ∀ n, (KWHx644.testEquiv (b n) : Carrier muX) = (t n : Carrier muX) := fun n => by
    simp only [b, LinearEquiv.apply_symm_apply]
  have hbae : ∀ n, ((t n : Carrier muX) : X3 → CValue) =ᵐ[muX] (b n).val := fun n => by
    rw [← hbt n]
    exact testEquiv_ae (b n)
  have hTb : ∀ n, KWHx644.T_d d hs (t n) =
      KWHx644.T_d d hs (KWHx644.testEquiv (b n)) := fun n => by
    have h : t n = (KWHx644.testEquiv (b n) : (KWHx644.T_d d hs).domain) :=
      Subtype.ext (hbt n).symm
    rw [h]
  -- one fixed cutoff applied to every representative
  let v : ℕ → KWHx612.testSpace := fun n =>
    ⟨fun x => ((chi x : ℝ) : ℂ) • (b n).val x, KWLeibSmul359.test_smul_real chi hchi (b n)⟩
  have hcu : (fun x => ((chi x : ℝ) : ℂ) • ((u : Carrier muX) : X3 → CValue) x) =ᵐ[muX]
      ((u : Carrier muX) : X3 → CValue) := by
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [hone x hxK, Complex.ofReal_one, one_smul]
    · rw [hx hxK, smul_zero]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro n
    have he : (v n).val = fun x => chi x • (b n).val x :=
      funext fun x => KWLeibSmul359.cast_smul (chi x) ((b n).val x)
    rw [he]
    exact tsupport_smul_subset_left chi (b n).val
  · have hval : ∀ n, (KWHx644.testEquiv (v n) : Carrier muX) =
        mulLp chi hchi.continuous C hCchi (t n : Carrier muX) := fun n => by
      apply Lp.ext
      filter_upwards [testEquiv_ae (v n),
        mulLp_ae chi hchi.continuous C hCchi (t n : Carrier muX), hbae n] with x h1 h2 h3
      rw [h1, h2, h3]
    have hu1 : mulLp chi hchi.continuous C hCchi (u : Carrier muX) = (u : Carrier muX) :=
      Lp.ext ((mulLp_ae chi hchi.continuous C hCchi _).trans hcu)
    have hlim := mulLp_tendsto chi hchi.continuous C hCchi ht1
    rw [hu1] at hlim
    exact (tendsto_congr hval).2 hlim
  · -- the output seam: chi * A u + commutator(u) = A u, from accepted371 and chi * u = u
    obtain ⟨y, hy1, hy2⟩ := KWCommDomain371.comm_domain d hs chi hchi ⟨C, hC⟩ u
    have hyu : y = u := Subtype.ext (Lp.ext (hy1.trans hcu))
    rw [hyu] at hy2
    have hseam : mulLp chi hchi.continuous C hCchi
          (LinearPMap.adjoint (KWHx644.T_d d hs) u) +
        comm chi hdc C hCd (u : Carrier muX) =
        LinearPMap.adjoint (KWHx644.T_d d hs) u := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (mulLp chi hchi.continuous C hCchi
          (LinearPMap.adjoint (KWHx644.T_d d hs) u)) (comm chi hdc C hCd (u : Carrier muX)),
        mulLp_ae chi hchi.continuous C hCchi (LinearPMap.adjoint (KWHx644.T_d d hs) u),
        comm_ae chi hdc C hCd (u : Carrier muX), hy2] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3]
      exact h4.symm
    -- each output is chi * T t_n + commutator(t_n), by accepted364 and T_d_rep
    have hval : ∀ n, KWHx644.T_d d hs (KWHx644.testEquiv (v n)) =
        mulLp chi hchi.continuous C hCchi (KWHx644.T_d d hs (t n)) +
          comm chi hdc C hCd (t n : Carrier muX) := fun n => by
      have hTt : ((KWHx644.T_d d hs (t n) : Carrier muX) : X3 → CValue) =ᵐ[muX]
          KWHx608.action603 d (b n).val := by
        rw [hTb n]
        exact KWHx644.T_d_rep d hs (b n)
      apply Lp.ext
      filter_upwards [KWHx644.T_d_rep d hs (v n),
        Lp.coeFn_add (mulLp chi hchi.continuous C hCchi (KWHx644.T_d d hs (t n)))
          (comm chi hdc C hCd (t n : Carrier muX)),
        mulLp_ae chi hchi.continuous C hCchi (KWHx644.T_d d hs (t n)),
        comm_ae chi hdc C hCd (t n : Carrier muX), hTt, hbae n] with x h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.add_apply, h3, h4, h5, h6]
      exact KWLeibAction364.action_smul_real d chi hchi (b n) x
    have hlim := (mulLp_tendsto chi hchi.continuous C hCchi ht2).add
      (comm_tendsto chi hdc C hCd ht1)
    rw [hseam] at hlim
    exact (tendsto_congr hval).2 hlim
end Input2SupportedGraphApproximation151
