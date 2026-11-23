import RowW01414
import RowW23414
import RowW45414
import RowW67414
/-! Job 414: MW-HYP conjunct (B) is REFUTED at the card binder `Lm := KWL0321.PhysLm0 k`.
The R-W2 field `u2 k m = G (height m)`, `G y = (y^2 • standardTriad, 0)`, lies in `KsetS k (PhysLm0 k) lam`
for every `lam ≤ -1/2` (all eight rows vanish, `row0`..`row7`), but not in `HmuS k mu` for any `mu > 0`:
on `y ≥ 3`, `rS = 4 - y` (Carriers268.lean:76), so the `HmuG` sup bound (:111-117) fails at the ceiling. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace KWConjB414
open KWTargetPerturbation KWMW268 KWMW272 KWL0321 KWConjB410

/-- All eight rows of the unscaled physical operator vanish at `V` off `y = 0`. -/
theorem Pstd_V (p : Point) (hy : p 3 ≠ 0) : Pstd V p = 0 := by
  funext r
  fin_cases r
  · exact row0 p hy
  · exact row1 p hy
  · exact row2 p hy
  · exact row3 p hy
  · exact row4 p hy
  · exact row5 p hy
  · exact row6 p hy
  · exact row7 p hy

/-- The witness on the model manifold (height profile only). -/
noncomputable def u2 (k : ℕ) : MState k := fun m => G (m.2 : ℝ)

theorem T_u2 (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : T268 k (u2 k) p = G (p 3) := by
  simp only [T268, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp]; rfl

theorem T_u2_ev (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : T268 k (u2 k) =ᶠ[𝓝 p] (fun q : Point => G (q 3)) :=
  Filter.eventually_of_mem ((Q0box_open k).mem_nhds hp) fun _ hq => T_u2 k hq

theorem u2_DomT (k : ℕ) : u2 k ∈ DomT k := fun p hp =>
  ((GV_diff p).congr_of_eventuallyEq (T_u2_ev k hp)).differentiableWithinAt

/-- (step 2) `u2` is in the kernel of the card binder `PhysLm0 k`. -/
theorem PhysLm0_u2 (k : ℕ) : PhysLm0 k (u2 k) = 0 := by
  funext m
  rw [Pi.zero_apply]
  show PhysLm pstdLin k (u2 k) m = 0
  rw [PhysLm_eq pstdLin k (u2_DomT k) m]
  unfold physT
  split_ifs with hq
  · rw [Pstd_local (corrOf (T268 k (u2 k))) V _ (T_u2_ev k hq) (GV_diff _)]
    exact Pstd_V _ hq.2.1.ne'
  · rfl

theorem rS_le4 {y : ℝ} (h0 : 0 ≤ y) (h4 : y ≤ 4) : rS y ≤ 4 := by
  have s0 := Real.smoothTransition.nonneg (y - 2)
  have s1 := Real.smoothTransition.le_one (y - 2)
  unfold rS; nlinarith

/-- Scalar jet profile of `u2`. -/
noncomputable def Jy (y : ℝ) : ℝ := ‖G y‖ ^ 2 + ∑ axis : Fin 4, ‖rS y • ((Pi.single axis (1 : ℝ) : Point) 3 • G' y)‖ ^ 2

theorem Jy_cont : Continuous Jy :=
  (G_cont.norm.pow 2).add (continuous_finset_sum _ fun _ _ =>
    (((rS_contDiff (n := 0)).continuous.smul (continuous_const.smul G'_cont)).norm.pow 2))

theorem jet_eq (k : ℕ) {p : Point} (hp : p ∈ Q0box k) : scaledJet (T268 k (u2 k)) p = Jy (p 3) := by
  unfold scaledJet
  have h3 : HasFDerivAt (fun q : Point => q 3) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) p :=
    hasFDerivAt_apply 3 p
  have hF := HasFDerivAt.comp (g := G) p (G_hasDeriv (p 3)).hasFDerivAt h3
  rw [T_u2 k hp, (T_u2_ev k hp).fderiv_eq,
    show (fun q : Point => G (q 3)) = G ∘ (fun q : Point => q 3) from rfl, hF.fderiv]
  rfl

theorem u2_lift_diff (k : ℕ) : DifferentiableOn ℝ (lift k (u2 k)) Slab := by
  intro p hp
  refine (GV_diff p).differentiableWithinAt.congr (fun q hq => ?_) ?_
  · simp only [lift, dif_pos (show q 3 ∈ Icc (0:ℝ) 4 from ⟨hq.1.le, hq.2.le⟩)]; rfl
  · simp only [lift, dif_pos (show p 3 ∈ Icc (0:ℝ) 4 from ⟨hp.1.le, hp.2.le⟩)]; rfl

/-- (step 2) `u2 ∈ XlamS k lam` whenever the weight exponent `-2 lam - 1` is nonnegative. -/
theorem u2_XlamS (k : ℕ) {lam : ℝ} (hlam : lam ≤ -1/2) : u2 k ∈ XlamS k lam := by
  refine ⟨u2_lift_diff k, u2_DomT k, ?_⟩
  set e : ℝ := -2 * lam - 1
  have he : 0 ≤ e := by simp only [e]; linarith
  obtain ⟨BJ, hBJ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn Jy_cont.continuousOn
  set M : ℝ := (4 : ℝ) ^ e * |BJ|
  have hbound : ∀ p ∈ Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (u2 k)) p) ≤ ENNReal.ofReal M := by
    intro p hp
    apply ENNReal.ofReal_le_ofReal
    unfold weightedDensity
    rw [jet_eq k hp]
    have hy := Q0box_y hp
    have hJ0 : 0 ≤ Jy (p 3) := by unfold Jy; positivity
    have hJ : Jy (p 3) ≤ |BJ| := by
      have := hBJ _ hy; rw [Real.norm_eq_abs, abs_of_nonneg hJ0] at this; exact this.trans (le_abs_self _)
    have hr0 : 0 ≤ rS (p 3) := (rS_pos hp.2.1 hp.2.2).le
    have hw : rS (p 3) ^ e ≤ (4 : ℝ) ^ e := Real.rpow_le_rpow hr0 (rS_le4 hy.1 hy.2) he
    exact mul_le_mul hw hJ hJ0 (by positivity)
  calc ∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensity lam (T268 k (u2 k)) p)
      ≤ ∫⁻ _ in Q0box k, ENNReal.ofReal M := setLIntegral_mono' (Q0box_open k).measurableSet hbound
    _ = ENNReal.ofReal M * volume (Q0box k) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (KWMW272X.Q0box_vol k)

/-- (step 2) `u2 ∈ KsetS k (PhysLm0 k) lam` for `lam ≤ -1/2` (contains the consumer window `lam = -1 + nu/2`). -/
theorem u2_KsetS (k : ℕ) {lam : ℝ} (hlam : lam ≤ -1/2) : u2 k ∈ KsetS k (PhysLm0 k) lam :=
  ⟨u2_XlamS k hlam, PhysLm0_u2 k⟩

theorem G_norm_ge (y : ℝ) : y ^ 2 ≤ ‖G y‖ := by
  have h1 : ‖(G y).1 0 0‖ ≤ ‖(G y).1 0‖ := norm_le_pi_norm _ _
  have h2 : ‖(G y).1 0‖ ≤ ‖(G y).1‖ := norm_le_pi_norm _ _
  have h3 : ‖(G y).1‖ ≤ ‖G y‖ := norm_fst_le _
  have h0 : (G y).1 0 0 = y ^ 2 := by simp [G, KWA4NahmTau.standardTriad]
  rw [h0, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)] at h1
  linarith

/-- The ceiling point at height `4 - δ`, tangential coordinates `0`. -/
noncomputable def pc (δ : ℝ) : Point := fun i => if i = 3 then 4 - δ else 0

theorem pc3 (δ : ℝ) : pc δ 3 = 4 - δ := by simp [pc]

theorem pc_mem (k : ℕ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : pc δ ∈ Q0box k := by
  have ha := a_pos k
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have : pc δ (Fin.castSucc j) = 0 := by
      simp only [pc]; rw [if_neg]; intro h; have := congrArg Fin.val h; simp at this; omega
    rw [this]; exact ⟨by linarith, ha⟩
  · show 0 < pc δ 3; rw [pc3]; linarith
  · show pc δ 3 < 4; rw [pc3]; linarith

/-- (step 3) `u2 ∉ HmuS k mu` for every `mu > 0`: the ceiling (`rS = 4 - y` on `y ≥ 3`) breaks the sup bound. -/
theorem u2_not_HmuS (k : ℕ) {mu : ℝ} (hmu : 0 < mu) : u2 k ∉ HmuS k mu := by
  rintro ⟨-, -, C, -, ⟨hsup, -⟩, -⟩
  set C' : ℝ := max C 0 + 1
  have hC1 : 1 ≤ C' := by simp only [C']; linarith [le_max_right C 0]
  have hC2 : C + 1 ≤ C' := by simp only [C']; linarith [le_max_left C 0]
  set δ : ℝ := C' ^ (-1 / mu)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hC1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hmu.le)
  have hδmu : δ ^ (-mu) = C' := by
    simp only [δ]; rw [← Real.rpow_mul (by linarith)]
    have : -1 / mu * -mu = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hp := pc_mem k hδ0 hδ1
  have hb := hsup _ hp
  have hy3 : pc δ 3 = 4 - δ := pc3 δ
  dsimp only at hb
  rw [T_u2 k hp, hy3, rS_hi (by linarith), show (4 : ℝ) - (4 - δ) = δ by ring, hδmu, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by linarith)] at hb
  have hG := G_norm_ge (4 - δ)
  have h9 : (9 : ℝ) ≤ (4 - δ) ^ 2 := by nlinarith
  have : C' * 9 ≤ C := by nlinarith
  linarith

/-- (step 4) Conjunct (B) fails at the card binder, for every `lam ≤ -1/2`. -/
theorem not_ConjB_Phys (k : ℕ) {lam : ℝ} (hlam : lam ≤ -1/2) : ¬ ConjB_Phys k lam := fun h =>
  u2_not_HmuS k (by norm_num : (0 : ℝ) < 1/2) (h (1/2) (by linarith) (by norm_num) (u2_KsetS k hlam))

/-- (step 4) Hence `MWHypS` fails at `PhysLm0 k` for EVERY `Gm` (via accepted `ConjB_of_MWHypS`). -/
theorem not_MWHypS_Phys (k : ℕ) (Gm : MSource k →ₗ[ℝ] MState k) {lam : ℝ} (hlam : lam ≤ -1/2) :
    ¬ MWHypS k (PhysLm0 k) Gm lam := fun h => not_ConjB_Phys k hlam (ConjB_of_MWHypS k _ Gm lam h)

/-- Consumer export (L-3fac0d34934e): the consumer window `lam = -1 + nu/2`, `nu ∈ (0, 1/4)`. -/
theorem refute_window (k : ℕ) {nu : ℝ} (h0 : 0 < nu) (h1 : nu < 1/4) :
    ¬ ConjB_Phys k (-1 + nu/2) ∧ ∀ Gm : MSource k →ₗ[ℝ] MState k, ¬ MWHypS k (PhysLm0 k) Gm (-1 + nu/2) :=
  ⟨not_ConjB_Phys k (by linarith), fun Gm => not_MWHypS_Phys k Gm (by linarith)⟩

end KWConjB414
