import Input2OrdinaryTangentialCutoff181
import Input2HeightCutoffProfile165
set_option autoImplicit false
open Set Filter KWSeamm280
open scoped Topology ContDiff
namespace Input2OrdinaryHeightTestGeometry181

noncomputable def b0 (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem b0_smooth : ContDiff ℝ ∞ b0 :=
  Input2HeightCutoffProfile165.profile_contDiff

theorem b0_diff : Differentiable ℝ b0 :=
  Input2HeightCutoffProfile165.profile_differentiable

theorem b0_abs (t : ℝ) : |b0 t| ≤ 1 :=
  Input2HeightCutoffProfile165.smooth_step_cutoff_family.2.1 t

theorem b0_zero {t : ℝ} (ht : t ≤ 1) : b0 t = 0 :=
  Input2HeightCutoffProfile165.smooth_step_cutoff_family.2.2.1 t ht

theorem b0_one {t : ℝ} (ht : 2 ≤ t) : b0 t = 1 :=
  Input2HeightCutoffProfile165.smooth_step_cutoff_family.2.2.2.1 t ht

theorem b0_deriv_two {t : ℝ} (ht : 2 ≤ t) : deriv b0 t = 0 :=
  Input2HeightCutoffProfile165.profile_deriv_eq_zero_of_two_le ht

noncomputable def win (u1 u2 v2 v1 y : ℝ) : ℝ :=
  b0 (1 + (y - u1) / (u2 - u1)) * b0 (1 + (v1 - y) / (v1 - v2))

theorem win_smooth (u1 u2 v2 v1 : ℝ) : ContDiff ℝ ∞ (win u1 u2 v2 v1) := by
  have hs1 : ContDiff ℝ ∞ (fun y : ℝ => 1 + (y - u1) / (u2 - u1)) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).div_const (u2 - u1))
  have hs2 : ContDiff ℝ ∞ (fun y : ℝ => 1 + (v1 - y) / (v1 - v2)) :=
    contDiff_const.add ((contDiff_const.sub contDiff_id).div_const (v1 - v2))
  exact (b0_smooth.comp hs1).mul (b0_smooth.comp hs2)

theorem win_diff (u1 u2 v2 v1 : ℝ) : Differentiable ℝ (win u1 u2 v2 v1) :=
  (win_smooth u1 u2 v2 v1).differentiable (mod_cast le_top)

theorem win_abs (u1 u2 v2 v1 y : ℝ) : |win u1 u2 v2 v1 y| ≤ 1 := by
  dsimp [win]
  rw [abs_mul]
  have h1 := b0_abs (1 + (y - u1) / (u2 - u1))
  have h2 := b0_abs (1 + (v1 - y) / (v1 - v2))
  nlinarith [abs_nonneg (b0 (1 + (y - u1) / (u2 - u1))),
    abs_nonneg (b0 (1 + (v1 - y) / (v1 - v2)))]

theorem win_supp_Icc {u1 u2 v2 v1 : ℝ} (hu : u1 < u2) (hv : v2 < v1) :
    Function.support (win u1 u2 v2 v1) ⊆ Icc u1 v1 := by
  intro y hy
  rw [Function.mem_support] at hy
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have hdiv : (y - u1) / (u2 - u1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hz : b0 (1 + (y - u1) / (u2 - u1)) = 0 := b0_zero (by linarith)
    apply hy
    dsimp [win]
    rw [hz, zero_mul]
  · by_contra hgt
    push_neg at hgt
    have hdiv : (v1 - y) / (v1 - v2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hz : b0 (1 + (v1 - y) / (v1 - v2)) = 0 := b0_zero (by linarith)
    apply hy
    dsimp [win]
    rw [hz, mul_zero]

theorem win_tsupp {u1 u2 v2 v1 : ℝ} (hu : u1 < u2) (hv : v2 < v1) :
    tsupport (win u1 u2 v2 v1) ⊆ Icc u1 v1 :=
  closure_minimal (win_supp_Icc hu hv) isClosed_Icc

theorem win_cs {u1 u2 v2 v1 : ℝ} (hu : u1 < u2) (hv : v2 < v1) :
    HasCompactSupport (win u1 u2 v2 v1) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) (win_tsupp hu hv)

theorem win_one {u1 u2 v2 v1 y : ℝ} (hu : u1 < u2) (hv : v2 < v1)
    (hy1 : u2 ≤ y) (hy2 : y ≤ v2) :
    win u1 u2 v2 v1 y = 1 := by
  have hdiv1 : 1 ≤ (y - u1) / (u2 - u1) := (one_le_div (by linarith)).mpr (by linarith)
  have hdiv2 : 1 ≤ (v1 - y) / (v1 - v2) := (one_le_div (by linarith)).mpr (by linarith)
  have ho1 : b0 (1 + (y - u1) / (u2 - u1)) = 1 := b0_one (by linarith)
  have ho2 : b0 (1 + (v1 - y) / (v1 - v2)) = 1 := b0_one (by linarith)
  dsimp [win]
  rw [ho1, ho2, mul_one]

theorem win_deriv_eq (u1 u2 v2 v1 y : ℝ) :
    deriv (win u1 u2 v2 v1) y =
      (deriv b0 (1 + (y - u1) / (u2 - u1)) * (1 / (u2 - u1))) *
          b0 (1 + (v1 - y) / (v1 - v2)) +
        b0 (1 + (y - u1) / (u2 - u1)) *
          (deriv b0 (1 + (v1 - y) / (v1 - v2)) * (-(1 / (v1 - v2)))) := by
  have haff1 : HasDerivAt (fun t : ℝ => 1 + (t - u1) / (u2 - u1)) (1 / (u2 - u1)) y :=
    (((hasDerivAt_id y).sub_const u1).div_const (u2 - u1)).const_add 1
  have haff2 : HasDerivAt (fun t : ℝ => 1 + (v1 - t) / (v1 - v2)) (-(1 / (v1 - v2))) y := by
    convert (((hasDerivAt_id y).const_sub v1).div_const (v1 - v2)).const_add 1 using 1
    ring
  have hc1 : HasDerivAt (b0 ∘ fun t : ℝ => 1 + (t - u1) / (u2 - u1))
      (deriv b0 (1 + (y - u1) / (u2 - u1)) * (1 / (u2 - u1))) y :=
    (b0_diff (1 + (y - u1) / (u2 - u1))).hasDerivAt.comp y haff1
  have hc2 : HasDerivAt (b0 ∘ fun t : ℝ => 1 + (v1 - t) / (v1 - v2))
      (deriv b0 (1 + (v1 - y) / (v1 - v2)) * (-(1 / (v1 - v2)))) y :=
    (b0_diff (1 + (v1 - y) / (v1 - v2))).hasDerivAt.comp y haff2
  exact (hc1.mul hc2).deriv

theorem win_deriv_zero {u1 u2 v2 v1 y : ℝ} (hu : u1 < u2) (hv : v2 < v1)
    (hy1 : u2 ≤ y) (hy2 : y ≤ v2) :
    deriv (win u1 u2 v2 v1) y = 0 := by
  rw [win_deriv_eq]
  have hdiv1 : 1 ≤ (y - u1) / (u2 - u1) := (one_le_div (by linarith)).mpr (by linarith)
  have hdiv2 : 1 ≤ (v1 - y) / (v1 - v2) := (one_le_div (by linarith)).mpr (by linarith)
  have hz1 : deriv b0 (1 + (y - u1) / (u2 - u1)) = 0 := b0_deriv_two (by linarith)
  have hz2 : deriv b0 (1 + (v1 - y) / (v1 - v2)) = 0 := b0_deriv_two (by linarith)
  rw [hz1, hz2]
  ring

theorem win_deriv_bound {u1 u2 v2 v1 : ℝ} (hu : u1 < u2) (hv : v2 < v1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |deriv (win u1 u2 v2 v1) y| ≤ M := by
  obtain ⟨D, hD_nonneg, hD_bound⟩ := Input2HeightCutoffProfile165.profile_deriv_bound
  have hD1 : 0 ≤ D / (u2 - u1) := div_nonneg hD_nonneg (by linarith)
  have hD2 : 0 ≤ D / (v1 - v2) := div_nonneg hD_nonneg (by linarith)
  refine ⟨D / (u2 - u1) + D / (v1 - v2), add_nonneg hD1 hD2, fun y => ?_⟩
  rw [win_deriv_eq]
  have hpos1 : 0 < 1 / (u2 - u1) := one_div_pos.mpr (by linarith)
  have hpos2 : 0 < 1 / (v1 - v2) := one_div_pos.mpr (by linarith)
  have hterm1 :
      |(deriv b0 (1 + (y - u1) / (u2 - u1)) * (1 / (u2 - u1))) *
        b0 (1 + (v1 - y) / (v1 - v2))| ≤ D / (u2 - u1) := by
    rw [abs_mul, abs_mul, abs_of_pos hpos1]
    have hd1 : |deriv b0 (1 + (y - u1) / (u2 - u1))| ≤ D :=
      hD_bound (1 + (y - u1) / (u2 - u1))
    have hb2 := b0_abs (1 + (v1 - y) / (v1 - v2))
    have hm1 : |deriv b0 (1 + (y - u1) / (u2 - u1))| * (1 / (u2 - u1)) *
        |b0 (1 + (v1 - y) / (v1 - v2))| ≤ D * (1 / (u2 - u1)) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hd1 hpos1.le) hb2
        (abs_nonneg _) (mul_nonneg hD_nonneg hpos1.le)
    linarith [show D * (1 / (u2 - u1)) * 1 = D / (u2 - u1) by ring]
  have hterm2 :
      |b0 (1 + (y - u1) / (u2 - u1)) *
        (deriv b0 (1 + (v1 - y) / (v1 - v2)) * (-(1 / (v1 - v2))))| ≤ D / (v1 - v2) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hpos2]
    have hb1 := b0_abs (1 + (y - u1) / (u2 - u1))
    have hd2 : |deriv b0 (1 + (v1 - y) / (v1 - v2))| ≤ D :=
      hD_bound (1 + (v1 - y) / (v1 - v2))
    have hm2 : |b0 (1 + (y - u1) / (u2 - u1))| *
        (|deriv b0 (1 + (v1 - y) / (v1 - v2))| * (1 / (v1 - v2))) ≤
        1 * (D * (1 / (v1 - v2))) :=
      mul_le_mul hb1 (mul_le_mul_of_nonneg_right hd2 hpos2.le)
        (mul_nonneg (abs_nonneg _) hpos2.le) zero_le_one
    linarith [show 1 * (D * (1 / (v1 - v2))) = D / (v1 - v2) by ring]
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

theorem lift_fderiv {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x v : X3) :
    fderiv ℝ (fun z : X3 => g (z 2)) x v = deriv g (x 2) * v 2 := by
  have hp : HasFDerivAt (fun z : X3 => z 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)) x :=
    hasFDerivAt_apply (2 : Fin 3) x
  have hf : HasFDerivAt (fun z : X3 => g (z 2))
      (deriv g (x 2) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)) x :=
    (hg (x 2)).hasDerivAt.comp_hasFDerivAt x hp
  rw [hf.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rfl

theorem prod_tsupp (tau : (ℝ × ℝ) → ℝ) (g : ℝ → ℝ) :
    tsupport (fun x : X3 => tau (x 0, x 1) * g (x 2)) ⊆
      {x : X3 | (x 0, x 1) ∈ tsupport tau ∧ x 2 ∈ tsupport g} := by
  have hproj01_cont : Continuous (fun x : X3 => (x 0, x 1)) :=
    (continuous_apply (0 : Fin 3)).prodMk (continuous_apply (1 : Fin 3))
  have hS1 : IsClosed {x : X3 | (x 0, x 1) ∈ tsupport tau} :=
    (isClosed_tsupport tau).preimage hproj01_cont
  have hS2 : IsClosed {x : X3 | x 2 ∈ tsupport g} :=
    (isClosed_tsupport g).preimage (continuous_apply (2 : Fin 3))
  refine closure_minimal ?_ (hS1.inter hS2)
  intro x hx
  rw [Function.mem_support] at hx
  exact ⟨subset_tsupport tau (Function.mem_support.mpr (left_ne_zero_of_mul hx)),
    subset_tsupport g (Function.mem_support.mpr (right_ne_zero_of_mul hx))⟩

theorem prod_cs {tau : (ℝ × ℝ) → ℝ} (htau_cs : HasCompactSupport tau)
    {g : ℝ → ℝ} (hg_cs : HasCompactSupport g) :
    HasCompactSupport (fun x : X3 => tau (x 0, x 1) * g (x 2)) := by
  let pack : (ℝ × ℝ) × ℝ → X3 := fun q => ![q.1.1, q.1.2, q.2]
  have hpack_cont : Continuous pack := by
    refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd
  have h_img_comp : IsCompact (pack '' (tsupport tau ×ˢ tsupport g)) :=
    (htau_cs.prod hg_cs).image hpack_cont
  refine IsCompact.of_isClosed_subset h_img_comp (isClosed_tsupport _) ?_
  intro x hx
  have hxS := prod_tsupp tau g hx
  refine ⟨((x 0, x 1), x 2), hxS, ?_⟩
  ext i
  fin_cases i <;> rfl

theorem exists_strict_strip {h : ℝ} (hh : 0 < h) {phi : ℝ → ℝ}
    (hphi_cs : HasCompactSupport phi) (hphi_sub : tsupport phi ⊆ Ioo 0 h) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < h ∧ tsupport phi ⊆ Ioo lo hi := by
  rcases (tsupport phi).eq_empty_or_nonempty with h_emp | h_ne
  · refine ⟨h / 3, 2 * h / 3, by linarith, by linarith, by linarith, ?_⟩
    rw [h_emp]
    exact empty_subset _
  · have hphi_comp : IsCompact (tsupport phi) := hphi_cs
    rcases hphi_comp.exists_isLeast h_ne with ⟨ymin, hymin_mem, hymin_least⟩
    rcases hphi_comp.exists_isGreatest h_ne with ⟨ymax, hymax_mem, hymax_great⟩
    have hymin_Ioo : ymin ∈ Ioo 0 h := hphi_sub hymin_mem
    have hymax_Ioo : ymax ∈ Ioo 0 h := hphi_sub hymax_mem
    have hymin_le_ymax : ymin ≤ ymax := hymin_least hymax_mem
    refine ⟨ymin / 2, (ymax + h) / 2, by linarith [hymin_Ioo.1],
      by linarith [hymin_Ioo.1, hymax_Ioo.2], by linarith [hymax_Ioo.2], ?_⟩
    intro y hy
    have h1 : ymin ≤ y := hymin_least hy
    have h2 : y ≤ ymax := hymax_great hy
    exact ⟨by linarith [hymin_Ioo.1], by linarith [hymax_Ioo.2]⟩

theorem ordinary_height_test_geometry
  (d : KWTargetApproximation.Data)
  (K : Set X3) (hK : IsCompact K)
  (hB : ∀ x ∈ K,
    0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) :
  ∃ tau : (ℝ × ℝ) → ℝ,
    ContDiff ℝ ∞ tau ∧
    HasCompactSupport tau ∧
    (∀ p : ℝ × ℝ, 0 ≤ tau p ∧ tau p ≤ 1) ∧
    tsupport tau ⊆ {p : ℝ × ℝ |
      0 < KWTargetApproximation.boundaryModulus d ![0, p.1, p.2]} ∧
    (∀ x ∈ K, (fun z : X3 => tau (z 0, z 1)) =ᶠ[𝓝 x]
      (fun _ : X3 => (1 : ℝ))) ∧
    (∀ (h : ℝ), 0 < h → ∀ phi : ℝ → ℝ,
      ContDiff ℝ ∞ phi → HasCompactSupport phi →
      tsupport phi ⊆ Ioo 0 h →
      ∃ lo hi : ℝ,
        0 < lo ∧ lo < hi ∧ hi < h ∧
        tsupport phi ⊆ Ioo lo hi ∧
        ∃ rho chi : X3 → ℝ,
          ContDiff ℝ ∞ rho ∧
          (∃ C : ℝ, ∀ x : X3, |rho x| ≤ C ∧
            ∀ j : Fin 3, |fderiv ℝ rho x (Pi.single j 1)| ≤ C) ∧
          tsupport rho ⊆ {x : X3 | 0 < x 2} ∧
          (∀ x : X3, lo ≤ x 2 → x 2 ≤ hi →
            rho x = 1 ∧
              ∀ j : Fin 3, fderiv ℝ rho x (Pi.single j 1) = 0) ∧
          ContDiff ℝ ∞ chi ∧
          HasCompactSupport chi ∧
          tsupport chi ⊆ {x : X3 | 0 < x 2} ∧
          (∀ x ∈ K ∩ tsupport rho, chi x = 1) ∧
          (∀ x ∈ tsupport chi,
            0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) ∧
          (let psi : X3 → ℝ := fun x => tau (x 0, x 1) * phi (x 2)
           ContDiff ℝ ∞ psi ∧
             HasCompactSupport psi ∧
             tsupport psi ⊆ {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi} ∧
             (∀ x ∈ K,
               psi x = phi (x 2) ∧
               fderiv ℝ psi x (Pi.single (2 : Fin 3) 1) = deriv phi (x 2) ∧
               ∀ j : Fin 2,
                 fderiv ℝ psi x (Pi.single j.castSucc 1) = 0))) := by
  rcases Input2OrdinaryTangentialCutoff181.ordinary_tangential_cutoff d K hK hB with
    ⟨tau, htau_smooth, htau_cs, htau_Icc, htau_ord, htau_one⟩
  refine ⟨tau, htau_smooth, htau_cs, htau_Icc, htau_ord, htau_one, ?_⟩
  intro h hh phi hphi_smooth hphi_cs hphi_sub
  rcases exists_strict_strip hh hphi_cs hphi_sub with
    ⟨lo, hi, hlo_pos, hlo_lt_hi, hhi_lt_h, hphi_sub_lohi⟩
  refine ⟨lo, hi, hlo_pos, hlo_lt_hi, hhi_lt_h, hphi_sub_lohi, ?_⟩
  have htau3_smooth : ContDiff ℝ ∞ (fun x : X3 => tau (x 0, x 1)) :=
    htau_smooth.comp ((contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk (contDiff_apply ℝ ℝ (1 : Fin 3)))
  let a1 : ℝ := lo / 4
  let a2 : ℝ := 2 * lo / 4
  let a3 : ℝ := 3 * lo / 4
  let b3 : ℝ := hi + (h - hi) / 4
  let b2 : ℝ := hi + 2 * (h - hi) / 4
  let b1 : ℝ := hi + 3 * (h - hi) / 4
  have ha1_pos : 0 < a1 := by dsimp [a1]; linarith
  have ha1_lt_a2 : a1 < a2 := by dsimp [a1, a2]; linarith
  have ha2_lt_a3 : a2 < a3 := by dsimp [a2, a3]; linarith
  have ha3_lt_lo : a3 < lo := by dsimp [a3]; linarith
  have hhi_lt_b3 : hi < b3 := by dsimp [b3]; linarith
  have hb3_lt_b2 : b3 < b2 := by dsimp [b3, b2]; linarith
  have hb2_lt_b1 : b2 < b1 := by dsimp [b2, b1]; linarith
  let rho1 : ℝ → ℝ := win a2 a3 b3 b2
  let kappa : ℝ → ℝ := win a1 a2 b2 b1
  let rho : X3 → ℝ := fun x => rho1 (x 2)
  let chi : X3 → ℝ := fun x => tau (x 0, x 1) * kappa (x 2)
  have hrho_tsupp_Icc : tsupport rho ⊆ {x : X3 | a2 ≤ x 2 ∧ x 2 ≤ b2} := by
    have hc1 : IsClosed {x : X3 | a2 ≤ x 2} :=
      isClosed_le continuous_const (continuous_apply (2 : Fin 3))
    have hc2 : IsClosed {x : X3 | x 2 ≤ b2} :=
      isClosed_le (continuous_apply (2 : Fin 3)) continuous_const
    refine closure_minimal ?_ (hc1.inter hc2)
    intro x hx
    exact win_supp_Icc ha2_lt_a3 hb3_lt_b2 hx
  obtain ⟨M, hM_nonneg, hM_bound⟩ := win_deriv_bound ha2_lt_a3 hb3_lt_b2
  refine ⟨rho, chi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (win_smooth a2 a3 b3 b2).comp (contDiff_apply ℝ ℝ (2 : Fin 3))
  · refine ⟨1 + M, fun x => ⟨?_, fun j => ?_⟩⟩
    · exact (win_abs a2 a3 b3 b2 (x 2)).trans (by linarith)
    · rw [lift_fderiv (win_diff a2 a3 b3 b2) x (Pi.single j 1), abs_mul]
      have hs : |(Pi.single j (1 : ℝ) : X3) 2| ≤ 1 := by
        by_cases hj : (2 : Fin 3) = j
        · subst hj; simp
        · rw [Pi.single_eq_of_ne hj]; simp
      have hm : |deriv rho1 (x 2)| * |(Pi.single j (1 : ℝ) : X3) 2| ≤ M * 1 :=
        mul_le_mul (hM_bound (x 2)) hs (abs_nonneg _) hM_nonneg
      linarith
  · intro x hx
    have hxIcc := hrho_tsupp_Icc hx
    show 0 < x 2
    linarith [hxIcc.1]
  · intro x hx_lo hx_hi
    refine ⟨win_one ha2_lt_a3 hb3_lt_b2 (by linarith) (by linarith), fun j => ?_⟩
    rw [lift_fderiv (win_diff a2 a3 b3 b2) x (Pi.single j 1)]
    rw [win_deriv_zero ha2_lt_a3 hb3_lt_b2 (by linarith) (by linarith), zero_mul]
  · exact htau3_smooth.mul ((win_smooth a1 a2 b2 b1).comp (contDiff_apply ℝ ℝ (2 : Fin 3)))
  · exact prod_cs htau_cs (win_cs ha1_lt_a2 hb2_lt_b1)
  · intro x hx
    have hx_kap : x 2 ∈ Icc a1 b1 :=
      win_tsupp ha1_lt_a2 hb2_lt_b1 (prod_tsupp tau kappa hx).2
    show 0 < x 2
    linarith [hx_kap.1]
  · rintro x ⟨hxK, hx_rho⟩
    have htau_x : tau (x 0, x 1) = 1 := (htau_one x hxK).self_of_nhds
    have hx_Icc := hrho_tsupp_Icc hx_rho
    have hkap_x : kappa (x 2) = 1 :=
      win_one ha1_lt_a2 hb2_lt_b1 hx_Icc.1 hx_Icc.2
    dsimp [chi]
    rw [htau_x, hkap_x, mul_one]
  · intro x hx
    have hx_tau : (x 0, x 1) ∈ tsupport tau := (prod_tsupp tau kappa hx).1
    have hx_ord : (x 0, x 1) ∈ {p : ℝ × ℝ |
        0 < KWTargetApproximation.boundaryModulus d ![0, p.1, p.2]} :=
      htau_ord hx_tau
    exact hx_ord
  · intro psi
    have hphi_diff : Differentiable ℝ phi :=
      hphi_smooth.differentiable (mod_cast le_top)
    refine ⟨htau3_smooth.mul (hphi_smooth.comp (contDiff_apply ℝ ℝ (2 : Fin 3))),
      prod_cs htau_cs hphi_cs, ?_, ?_⟩
    · intro x hx
      have hx_phi : x 2 ∈ Ioo lo hi := hphi_sub_lohi (prod_tsupp tau phi hx).2
      exact ⟨hx_phi.1.le, hx_phi.2.le⟩
    · intro x hxK
      have htau_x : tau (x 0, x 1) = 1 := (htau_one x hxK).self_of_nhds
      have hpsi_val : psi x = phi (x 2) := by
        change tau (x 0, x 1) * phi (x 2) = phi (x 2)
        rw [htau_x, one_mul]
      have hev_psi : psi =ᶠ[𝓝 x] (fun z : X3 => phi (z 2)) := by
        filter_upwards [htau_one x hxK] with z hz
        change tau (z 0, z 1) * phi (z 2) = phi (z 2)
        rw [hz, one_mul]
      have hpsi_fderiv : fderiv ℝ psi x = fderiv ℝ (fun z : X3 => phi (z 2)) x :=
        hev_psi.fderiv_eq
      refine ⟨hpsi_val, ?_, ?_⟩
      · rw [hpsi_fderiv, lift_fderiv hphi_diff x (Pi.single (2 : Fin 3) 1)]
        have hs2 : (Pi.single (2 : Fin 3) (1 : ℝ) : X3) 2 = 1 := by simp
        rw [hs2, mul_one]
      · intro j
        have hne : (2 : Fin 3) ≠ j.castSucc := by fin_cases j <;> decide
        rw [hpsi_fderiv, lift_fderiv hphi_diff x (Pi.single j.castSucc 1)]
        have hsj : (Pi.single j.castSucc (1 : ℝ) : X3) 2 = 0 := by
          rw [Pi.single_eq_of_ne hne]
        rw [hsj, mul_zero]
end Input2OrdinaryHeightTestGeometry181
