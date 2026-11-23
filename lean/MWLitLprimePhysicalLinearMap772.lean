import MWLitXprimeCompleteSpace770

set_option autoImplicit false

namespace MWLitLprimePhysicalLinearMap772

open Set Filter
open scoped Topology BigOperators
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545

/-!
# MWLitLprimePhysicalLinearMap772 (Contract 771 Unit U1a: `LPRIME-LIN`)

Target `MW-LIT-D23-U1A-LPRIME-PHYSICAL-LINEAR-MAP-772-Lean` (branch `mwlit-u1a-772-2f5a35`).
At `(k, mu, gamma) = (0, 0, 1/3)`, period `6`, scale `rho y = y`, on `Q = Q0box 0` and
`Slab = {p | 0 < p 3 ∧ p 3 < 4}`:
1. Lift the rational 24×24 symbol matrices `KWXprimeU0.M i`, `KWXprimeU0.B1`, and the output
   packing matrix `J = 1` (CONTRACT665 D0 / WEAK4:47) to real fibre linear maps
   `Mop i, B1op, Jop : St →ₗ[ℝ] St` via the `XprimeU0:352-353` template
   `flat.symm.toLinearMap ∘ₗ Matrix.toLin' (·.map (Rat.cast : ℚ → ℝ)) ∘ₗ flat.toLinearMap`.
2. Define the canonical chart field `lphysField x` of the physical operator on `Xprime`, prove its
   height-weighted `RhoBound` on `Q0box 0` (`lphys_rho_weighted`), transport it via
   `KWX4Membership365.ratio_multiplier` (`rS y / y`) to the old `rS`-weighted `C0Bound 0 (1/3)`
   estimate (`lphys_c0bound`), and establish membership of `KWX4Membership365.raw (lphysField x)` in
   `FmuSub 0 St (1/3) 0` (`lphys_fmuSub_mem`, Review 771 C1 qualification).
3. Prove `HasPeriodicRep 0 0` (`FPred` clauses 1–3, `FprimeCore255:22-25`) for the quotient class
   `lphysFmuQ x : FmuQ 0 St (1/3) 0`, and assemble the physical linear map
   `LphysPer : KWXprimeU1.Xprime →ₗ[ℝ] KWGraph545.Fper540 0 0` together with `lphys_chart` and
   `lphys_fpred_clauses123`.
-/

/-! ### 1. Output packing `J` and lifted fibre maps `Mop`, `B1op`, `Jop` -/

/-- CONTRACT665 D0 / WEAK4:47 output packing matrix in the 24-component `KWXprimeU0.flat` basis.
Because `KWXprimeU0.M i` and `KWXprimeU0.B1` emit their 24 rows in the `Value` order
`(Q01,Q02,Q03,Q12,Q13,Q23,G,S)` (`XprimeU0.lean:18-20`) and `KWXprimeU0.flat.symm` unpacks rows
`0..3` and `4..7` directly to `((q0,q1,q2,q3),(q4,q5,q6,q7)) : St`, the 24×24 coordinate matrix of
`J(q) = ((q0,q1,q2,q3),(q4,q5,q6,q7))` is `(1 : Matrix (Fin 24) (Fin 24) ℚ)`. -/
noncomputable def J : Matrix (Fin 24) (Fin 24) ℚ := 1

/-- Principal symbol fibre linear maps `Mop i : St →ₗ[ℝ] St`, lifted by the `XprimeU0:352-353` template. -/
noncomputable def Mop (i : Fin 4) : KWFmu370.St →ₗ[ℝ] KWFmu370.St :=
  KWXprimeU0.flat.symm.toLinearMap ∘ₗ
    Matrix.toLin' ((KWXprimeU0.M i).map (Rat.cast : ℚ → ℝ)) ∘ₗ
    KWXprimeU0.flat.toLinearMap

/-- Zero-order symbol fibre linear map `B1op : St →ₗ[ℝ] St`, lifted by the `XprimeU0:352-353` template. -/
noncomputable def B1op : KWFmu370.St →ₗ[ℝ] KWFmu370.St :=
  KWXprimeU0.flat.symm.toLinearMap ∘ₗ
    Matrix.toLin' (KWXprimeU0.B1.map (Rat.cast : ℚ → ℝ)) ∘ₗ
    KWXprimeU0.flat.toLinearMap

/-- Output packing fibre linear map `Jop : St →ₗ[ℝ] St`, lifted by the `XprimeU0:352-353` template. -/
noncomputable def Jop : KWFmu370.St →ₗ[ℝ] KWFmu370.St :=
  KWXprimeU0.flat.symm.toLinearMap ∘ₗ
    Matrix.toLin' (J.map (Rat.cast : ℚ → ℝ)) ∘ₗ
    KWXprimeU0.flat.toLinearMap

theorem J_map_cast : J.map (Rat.cast : ℚ → ℝ) = (1 : Matrix (Fin 24) (Fin 24) ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [J, Matrix.one_apply, hij]

theorem Jop_apply (v : KWFmu370.St) : Jop v = v := by
  simp [Jop, J_map_cast, Matrix.toLin'_one]

/-! ### 2. Norm bound, continuity, and `RhoBound` preservation for fibre linear maps -/

noncomputable def basisSt (k : Fin 24) : KWFmu370.St :=
  KWXprimeU0.flat.symm (Pi.single k 1)

theorem flat_apply_eq_sum (v : KWFmu370.St) :
    KWXprimeU0.flat v = ∑ k : Fin 24, (KWXprimeU0.flat v k) • (Pi.single k (1 : ℝ) : Fin 24 → ℝ) := by
  ext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem st_eq_sum_basis (v : KWFmu370.St) :
    v = ∑ k : Fin 24, (KWXprimeU0.flat v k) • basisSt k := by
  have h1 : KWXprimeU0.flat.symm (KWXprimeU0.flat v) =
      KWXprimeU0.flat.symm
        (∑ k : Fin 24, (KWXprimeU0.flat v k) • (Pi.single k (1 : ℝ) : Fin 24 → ℝ)) :=
    congrArg KWXprimeU0.flat.symm (flat_apply_eq_sum v)
  calc
    v = KWXprimeU0.flat.symm (KWXprimeU0.flat v) := (KWXprimeU0.flat.symm_apply_apply v).symm
    _ = KWXprimeU0.flat.symm
          (∑ k : Fin 24, (KWXprimeU0.flat v k) • (Pi.single k (1 : ℝ) : Fin 24 → ℝ)) := h1
    _ = ∑ k : Fin 24, (KWXprimeU0.flat v k) • basisSt k := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, basisSt]

theorem apply_eq_sum_basis (A : KWFmu370.St →ₗ[ℝ] KWFmu370.St) (v : KWFmu370.St) :
    A v = ∑ k : Fin 24, (KWXprimeU0.flat v k) • A (basisSt k) := by
  have h1 : A v = A (∑ k : Fin 24, (KWXprimeU0.flat v k) • basisSt k) :=
    congrArg A (st_eq_sum_basis v)
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul A _ _

theorem abs_fst_le_norm (v : KWFmu370.St) (i : Fin 4) (c : Fin 3) :
    |v.1 i c| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (v.1 i) c).trans ((norm_le_pi_norm v.1 i).trans (norm_fst_le v))

theorem abs_snd_le_norm (v : KWFmu370.St) (i : Fin 4) (c : Fin 3) :
    |v.2 i c| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (v.2 i) c).trans ((norm_le_pi_norm v.2 i).trans (norm_snd_le v))

theorem abs_flat_le_norm (v : KWFmu370.St) (k : Fin 24) :
    |KWXprimeU0.flat v k| ≤ ‖v‖ := by
  change |KWXprimeU0.flatFun v k| ≤ ‖v‖
  unfold KWXprimeU0.flatFun
  split_ifs with h
  · exact abs_fst_le_norm v _ _
  · exact abs_snd_le_norm v _ _

noncomputable def linBound (A : KWFmu370.St →ₗ[ℝ] KWFmu370.St) : ℝ :=
  ∑ k : Fin 24, ‖A (basisSt k)‖

theorem linBound_nonneg (A : KWFmu370.St →ₗ[ℝ] KWFmu370.St) : 0 ≤ linBound A :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_sum_st_le {ι : Type*} (s : Finset ι) (g : ι → KWFmu370.St) :
    ‖∑ k ∈ s, g k‖ ≤ ∑ k ∈ s, ‖g k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm_add_le _ _).trans (add_le_add_left ih _)

theorem norm_lin_le (A : KWFmu370.St →ₗ[ℝ] KWFmu370.St) (v : KWFmu370.St) :
    ‖A v‖ ≤ linBound A * ‖v‖ := by
  rw [apply_eq_sum_basis A v]
  calc
    ‖∑ k : Fin 24, (KWXprimeU0.flat v k) • A (basisSt k)‖ ≤
        ∑ k : Fin 24, ‖(KWXprimeU0.flat v k) • A (basisSt k)‖ :=
      norm_sum_st_le Finset.univ (fun k => (KWXprimeU0.flat v k) • A (basisSt k))
    _ = ∑ k : Fin 24, |KWXprimeU0.flat v k| * ‖A (basisSt k)‖ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin 24, ‖v‖ * ‖A (basisSt k)‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_right (abs_flat_le_norm v k) (norm_nonneg _)
    _ = linBound A * ‖v‖ := by
      rw [← Finset.mul_sum, mul_comm, linBound]

theorem continuous_fst_apply (i : Fin 4) (c : Fin 3) :
    Continuous (fun v : KWFmu370.St => v.1 i c) :=
  (continuous_apply c).comp ((continuous_apply i).comp continuous_fst)

theorem continuous_snd_apply (i : Fin 4) (c : Fin 3) :
    Continuous (fun v : KWFmu370.St => v.2 i c) :=
  (continuous_apply c).comp ((continuous_apply i).comp continuous_snd)

theorem continuous_flat_apply (k : Fin 24) :
    Continuous (fun v : KWFmu370.St => KWXprimeU0.flat v k) := by
  change Continuous (fun v : KWFmu370.St => KWXprimeU0.flatFun v k)
  unfold KWXprimeU0.flatFun
  split_ifs with h
  · exact continuous_fst_apply _ _
  · exact continuous_snd_apply _ _

theorem continuous_lin (A : KWFmu370.St →ₗ[ℝ] KWFmu370.St) : Continuous A := by
  have h : (A : KWFmu370.St → KWFmu370.St) =
      fun v => ∑ k : Fin 24, (KWXprimeU0.flat v k) • A (basisSt k) :=
    funext (apply_eq_sum_basis A)
  rw [h]
  exact continuous_finset_sum _ fun k _ => (continuous_flat_apply k).smul continuous_const

theorem RhoBound_lin (A : KWFmu370.St →ₗ[ℝ] KWFmu370.St) {C : ℝ} {f : Point → KWFmu370.St}
    (hf : KWFprime255.RhoBound C f) :
    KWFprime255.RhoBound (linBound A * C) (fun p => A (f p)) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hd => ?_⟩
  · exact (norm_lin_le A (f p)).trans (mul_le_mul_of_nonneg_left (hf.1 p hp) (linBound_nonneg A))
  · have hsub : A (f p) - A (f q) = A (f p - f q) := (map_sub A (f p) (f q)).symm
    rw [hsub]
    calc
      ‖A (f p - f q)‖ ≤ linBound A * ‖f p - f q‖ := norm_lin_le A (f p - f q)
      _ ≤ linBound A * (C * (dist p q / p 3) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hf.2 p hp q hq hd) (linBound_nonneg A)
      _ = (linBound A * C) * (dist p q / p 3) ^ (1 / 3 : ℝ) := by ring

theorem RhoBound_sum {ι : Type*} (s : Finset ι) (C : ι → ℝ)
    (f : ι → Point → KWFmu370.St)
    (hf : ∀ i ∈ s, KWFprime255.RhoBound (C i) (f i)) :
    KWFprime255.RhoBound (∑ i ∈ s, C i) (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using KWXprimeU1.RhoBound_zero
  | @insert a s ha ih =>
    have hfun : (fun p => ∑ i ∈ insert a s, f i p) =
        (f a + fun p => ∑ i ∈ s, f i p) := by
      funext p
      simp [Finset.sum_insert ha, Pi.add_apply]
    rw [Finset.sum_insert ha, hfun]
    exact KWXprimeU1.RhoBound_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### 3. Physical chart field `lphysField` and intermediate codomain memberships (Review 771 C1) -/

/-- Canonical physical chart field associated to `x : Xprime`. -/
noncomputable def lphysField (x : KWXprimeU1.Xprime) (p : Point) : KWFmu370.St :=
  Jop (∑ i : Fin 4, Mop i (fderiv ℝ (KWHmu396.Tq 0 0 x.val) p (Pi.single i 1)) +
    (p 3)⁻¹ • B1op (KWHmu396.Tq 0 0 x.val p))

/-- Height-weighted physical field expressed directly in terms of `RhoD` and `Tq`. -/
noncomputable def lphysWeighted (x : KWXprimeU1.Xprime) (p : Point) : KWFmu370.St :=
  Jop (∑ i : Fin 4, Mop i (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) i p) +
    B1op (KWHmu396.Tq 0 0 x.val p))

theorem smul_lphysField_eq_weighted (x : KWXprimeU1.Xprime) {p : Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    p 3 • lphysField x p = lphysWeighted x p := by
  have hy : p 3 ≠ 0 := ne_of_gt hp.2.1
  unfold lphysField lphysWeighted KWXprimeU1.RhoD
  rw [← map_smul Jop, smul_add, Finset.smul_sum, smul_smul, mul_inv_cancel₀ hy, one_smul]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

theorem lphysWeighted_rho (x : KWXprimeU1.Xprime) :
    ∃ C : ℝ, 0 ≤ C ∧ KWFprime255.RhoBound C (lphysWeighted x) := by
  obtain ⟨C, hC, h0, hD⟩ := KWXprimeCore292.rho_val x
  have hsum : KWFprime255.RhoBound (∑ i : Fin 4, linBound (Mop i) * C)
      (fun p => ∑ i : Fin 4, Mop i (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) i p)) :=
    RhoBound_sum Finset.univ (fun i => linBound (Mop i) * C)
      (fun i p => Mop i (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) i p))
      (fun i _ => RhoBound_lin (Mop i) (hD i))
  have hb1 : KWFprime255.RhoBound (linBound B1op * C)
      (fun p => B1op (KWHmu396.Tq 0 0 x.val p)) :=
    RhoBound_lin B1op h0
  have hadd : KWFprime255.RhoBound
      ((∑ i : Fin 4, linBound (Mop i) * C) + linBound B1op * C)
      (fun p => (∑ i : Fin 4, Mop i (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) i p)) +
        B1op (KWHmu396.Tq 0 0 x.val p)) :=
    KWXprimeU1.RhoBound_add hsum hb1
  have hj : KWFprime255.RhoBound
      (linBound Jop * ((∑ i : Fin 4, linBound (Mop i) * C) + linBound B1op * C))
      (lphysWeighted x) :=
    RhoBound_lin Jop hadd
  refine ⟨linBound Jop * ((∑ i : Fin 4, linBound (Mop i) * C) + linBound B1op * C), ?_, hj⟩
  exact mul_nonneg (linBound_nonneg Jop)
    (add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (linBound_nonneg (Mop i)) hC)
      (mul_nonneg (linBound_nonneg B1op) hC))

/-- Height-weighted `RhoBound` on `Q0box 0` for `p ↦ p 3 • lphysField x p`. -/
theorem lphys_rho_weighted (x : KWXprimeU1.Xprime) :
    ∃ C : ℝ, 0 ≤ C ∧ KWFprime255.RhoBound C (fun p => p 3 • lphysField x p) := by
  obtain ⟨C, hC, hW⟩ := lphysWeighted_rho x
  refine ⟨C, hC, KWXprimeU1.RhoBound_congr ?_ hW⟩
  intro p hp
  exact (smul_lphysField_eq_weighted x hp).symm

theorem wt_raw_lphysField (x : KWXprimeU1.Xprime) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    KWFmu370.wt 0 0 (KWX4Membership365.raw (lphysField x)) p =
      KWX4Membership365.ratio (p 3) • (p 3 • lphysField x p) := by
  have hy : p 3 ≠ 0 := ne_of_gt hp.2.1
  have hT : KWMW268.TV 0 KWFmu370.St (KWX4Membership365.raw (lphysField x)) p = lphysField x p :=
    KWX4Membership365.T_raw (lphysField x) hp
  unfold KWFmu370.wt KWX4Membership365.ratio
  change rS (p 3) ^ (-((0 : ℝ) - 1)) • KWMW268.TV 0 KWFmu370.St (KWX4Membership365.raw (lphysField x)) p =
    (rS (p 3) / p 3) • (p 3 • lphysField x p)
  rw [zero_sub, neg_neg, Real.rpow_one, hT, smul_smul, div_mul_cancel₀ _ hy]

/-- Review 771 C1 qualification: old `rS`-weighted `C0Bound 0 (1/3)` on `Q0box 0` for the raw
torus state `KWX4Membership365.raw (lphysField x)`, proved via `rS y / y` (`ratio_multiplier`). -/
theorem lphys_c0bound (x : KWXprimeU1.Xprime) :
    ∃ D : ℝ, 0 ≤ D ∧
      KWMW268.C0Bound 0 (1 / 3) D
        (KWFmu370.wt 0 0 (KWX4Membership365.raw (lphysField x))) := by
  obtain ⟨C, hC, hRho⟩ := lphys_rho_weighted x
  obtain ⟨L, hL, hlip⟩ := KWX4Membership365.ratio_lipschitz
  refine ⟨C * (1 + 4 * L), mul_nonneg hC (by linarith), ?_⟩
  exact KWFmu370.C0Bound_congr (fun p hp => (wt_raw_lphysField x hp).symm)
    (KWX4Membership365.ratio_multiplier hC hL hlip hRho)

/-- Review 771 C1 qualification: membership of `KWX4Membership365.raw (lphysField x)` in the
carrier submodule `KWFmu370.FmuSub 0 KWFmu370.St (1/3) 0` (`FmuG 0 St (1/3) 0`). -/
theorem lphys_fmuSub_mem (x : KWXprimeU1.Xprime) :
    KWX4Membership365.raw (lphysField x) ∈ KWFmu370.FmuSub 0 KWFmu370.St (1 / 3) 0 :=
  lphys_c0bound x

/-- Quotient image in `Fraw540 0 0 = FmuQ 0 St (1/3) 0`. -/
noncomputable def lphysFmuQ (x : KWXprimeU1.Xprime) : KWFmu387.FmuQ 0 KWFmu370.St (1 / 3) 0 :=
  KWFmu387.mkQ' 0 KWFmu370.St (1 / 3) 0 ⟨KWX4Membership365.raw (lphysField x), lphys_fmuSub_mem x⟩

theorem lphysFmuQ_chart (x : KWXprimeU1.Xprime) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (lphysFmuQ x) p = lphysField x p := by
  unfold lphysFmuQ
  rw [KWFmu387.TVq_mk]
  exact KWX4Membership365.T_raw (lphysField x) hp

/-! ### 4. Slab witness `lphysSlab` and `HasPeriodicRep 0 0` (`FPred` clauses 1–3) -/

/-- Whole-slab representative constructed from a `C¹` periodic slab witness `U` of `x : Xprime`. -/
noncomputable def lphysSlab (U : Point → KWFmu370.St) (p : Point) : KWFmu370.St :=
  Jop (∑ i : Fin 4, Mop i (fderiv ℝ U p (Pi.single i 1)) +
    (p 3)⁻¹ • B1op (U p))

theorem lphysSlab_continuousOn {U : Point → KWFmu370.St}
    (hU : ContDiffOn ℝ 1 U KWMW272.Slab) :
    ContinuousOn (lphysSlab U) KWMW272.Slab := by
  have hsum : ContinuousOn
      (fun p : Point => ∑ i : Fin 4, Mop i (fderiv ℝ U p (Pi.single i 1))) KWMW272.Slab := by
    refine continuousOn_finset_sum Finset.univ fun i _ => ?_
    have hd : ContinuousOn (fun p : Point => fderiv ℝ U p (Pi.single i 1)) KWMW272.Slab :=
      (hU.continuousOn_fderiv_of_isOpen KWMW272.Slab_open le_rfl).clm_apply continuousOn_const
    exact (continuous_lin (Mop i)).comp_continuousOn hd
  have hinv : ContinuousOn (fun p : Point => (p 3)⁻¹) KWMW272.Slab :=
    (continuous_apply (3 : Fin 4)).continuousOn.inv₀ fun p hp => ne_of_gt hp.1
  have hb1 : ContinuousOn (fun p : Point => B1op (U p)) KWMW272.Slab :=
    (continuous_lin B1op).comp_continuousOn hU.continuousOn
  exact (continuous_lin Jop).comp_continuousOn (hsum.add (hinv.smul hb1))

theorem fderiv_translate_slab {U : Point → KWFmu370.St} {v : Point}
    (hf : ∀ x ∈ KWMW272.Slab, U (x + v) = U x) {p : Point} (hp : p ∈ KWMW272.Slab) :
    fderiv ℝ U (p + v) = fderiv ℝ U p := by
  have hev : (fun x : Point => U (x + v)) =ᶠ[𝓝 p] U :=
    Filter.eventuallyEq_of_mem (KWMW272.Slab_open.mem_nhds hp) hf
  rw [← fderiv_comp_add_right, hev.fderiv_eq]

theorem lphysSlab_periodicInterior {U : Point → KWFmu370.St}
    (hper : KWGraph545.PeriodicInterior 0 U) :
    KWGraph545.PeriodicInterior 0 (lphysSlab U) := by
  intro p hp j
  let v : Point := Pi.single (Fin.castSucc j) (2 * KWMW268.a 0)
  have hv3 : v 3 = 0 := by
    have hne : (3 : Fin 4) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
    exact Pi.single_eq_of_ne hne _
  have hf : ∀ x ∈ KWMW272.Slab, U (x + v) = U x := fun x hx => hper x hx j
  have hfd : fderiv ℝ U (p + v) = fderiv ℝ U p := fderiv_translate_slab hf hp
  have hp3 : (p + v) 3 = p 3 := by rw [Pi.add_apply, hv3, add_zero]
  have hUp : U (p + v) = U p := hf p hp
  change lphysSlab U (p + v) = lphysSlab U p
  unfold lphysSlab
  rw [hfd, hp3, hUp]

theorem lphysSlab_eqOn_Q0box {x : KWXprimeU1.Xprime} {U : Point → KWFmu370.St}
    (hU_eq : Set.EqOn U (KWHmu396.Tq 0 0 x.val) (KWMW268.Q0box 0)) :
    Set.EqOn (lphysSlab U) (KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (lphysFmuQ x)) (KWMW268.Q0box 0) := by
  intro p hp
  have hev : U =ᶠ[𝓝 p] KWHmu396.Tq 0 0 x.val :=
    Filter.eventuallyEq_of_mem ((KWMW268Open286.Q0box_open 0).mem_nhds hp) hU_eq
  rw [lphysFmuQ_chart x hp]
  unfold lphysSlab lphysField
  rw [hev.fderiv_eq, hU_eq hp]

/-- Membership of `lphysFmuQ x` in `Fper540 0 0 = FperSub540 0 0` (`HasPeriodicRep 0 0`). -/
theorem lphys_hasPeriodicRep (x : KWXprimeU1.Xprime) :
    KWGraph545.HasPeriodicRep 0 0 (lphysFmuQ x) := by
  obtain ⟨U, hU_c1, hU_per, hU_eq, -, -⟩ := x.property
  exact ⟨lphysSlab U, lphysSlab_continuousOn hU_c1, lphysSlab_periodicInterior hU_per,
    lphysSlab_eqOn_Q0box hU_eq⟩

/-! ### 5. Linearity and assembly of `LphysPer : Xprime →ₗ[ℝ] Fper540 0 0` -/

theorem fderiv_eq_inv_smul_RhoD (U : Point → KWFmu370.St) (i : Fin 4) {p : Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    fderiv ℝ U p (Pi.single i 1) = (p 3)⁻¹ • KWXprimeU1.RhoD U i p := by
  have hy : p 3 ≠ 0 := ne_of_gt hp.2.1
  unfold KWXprimeU1.RhoD
  rw [smul_smul, inv_mul_cancel₀ hy, one_smul]

theorem fderiv_Tq_add (x y : KWXprimeU1.Xprime) (i : Fin 4) {p : Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    fderiv ℝ (KWHmu396.Tq 0 0 (x + y).val) p (Pi.single i 1) =
      fderiv ℝ (KWHmu396.Tq 0 0 x.val) p (Pi.single i 1) +
        fderiv ℝ (KWHmu396.Tq 0 0 y.val) p (Pi.single i 1) := by
  rw [fderiv_eq_inv_smul_RhoD _ i hp, fderiv_eq_inv_smul_RhoD _ i hp, fderiv_eq_inv_smul_RhoD _ i hp,
    MWLitXprimeUniformSlotLimit755.RhoD_Tq_add x y i hp, smul_add]

theorem RhoD_Tq_smul (c : ℝ) (x : KWXprimeU1.Xprime) (i : Fin 4) {p : Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    KWXprimeU1.RhoD (KWHmu396.Tq 0 0 (c • x).val) i p =
      c • KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) i p := by
  obtain ⟨u, hu, -, hue, -, -⟩ := x.property
  have hcu : Set.EqOn (c • u) (KWHmu396.Tq 0 0 (c • x).val) (KWMW268.Q0box 0) := by
    intro q hq
    rw [KWXprimeU1.Xprime_smul_val, map_smul, Pi.smul_apply, Pi.smul_apply, hue hq]
  rw [← KWXprimeCore292.RhoD_congr hcu i hp,
    KWXprimeU1.RhoD_smul c hu i (KWXprimeU1.Q_sub_slab hp), Pi.smul_apply,
    KWXprimeCore292.RhoD_congr hue i hp]

theorem fderiv_Tq_smul (c : ℝ) (x : KWXprimeU1.Xprime) (i : Fin 4) {p : Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    fderiv ℝ (KWHmu396.Tq 0 0 (c • x).val) p (Pi.single i 1) =
      c • fderiv ℝ (KWHmu396.Tq 0 0 x.val) p (Pi.single i 1) := by
  rw [fderiv_eq_inv_smul_RhoD _ i hp, fderiv_eq_inv_smul_RhoD _ i hp,
    RhoD_Tq_smul c x i hp, smul_comm]

theorem lphysField_add (x y : KWXprimeU1.Xprime) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    lphysField (x + y) p = lphysField x p + lphysField y p := by
  unfold lphysField
  have hsum : (∑ i : Fin 4, Mop i (fderiv ℝ (KWHmu396.Tq 0 0 (x + y).val) p (Pi.single i 1))) =
      (∑ i : Fin 4, Mop i (fderiv ℝ (KWHmu396.Tq 0 0 x.val) p (Pi.single i 1))) +
        (∑ i : Fin 4, Mop i (fderiv ℝ (KWHmu396.Tq 0 0 y.val) p (Pi.single i 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_Tq_add x y i hp, map_add]
  have hb1 : (p 3)⁻¹ • B1op (KWHmu396.Tq 0 0 (x + y).val p) =
      (p 3)⁻¹ • B1op (KWHmu396.Tq 0 0 x.val p) + (p 3)⁻¹ • B1op (KWHmu396.Tq 0 0 y.val p) := by
    rw [MWLitXprimeUniformSlotLimit755.Tq_add_pt x y p, map_add, smul_add]
  rw [hsum, hb1, ← map_add Jop]
  congr 1
  abel

theorem lphysField_smul (c : ℝ) (x : KWXprimeU1.Xprime) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    lphysField (c • x) p = c • lphysField x p := by
  unfold lphysField
  have hsum : (∑ i : Fin 4, Mop i (fderiv ℝ (KWHmu396.Tq 0 0 (c • x).val) p (Pi.single i 1))) =
      c • (∑ i : Fin 4, Mop i (fderiv ℝ (KWHmu396.Tq 0 0 x.val) p (Pi.single i 1))) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_Tq_smul c x i hp, map_smul]
  have hb1 : (p 3)⁻¹ • B1op (KWHmu396.Tq 0 0 (c • x).val p) =
      c • ((p 3)⁻¹ • B1op (KWHmu396.Tq 0 0 x.val p)) := by
    rw [KWXprimeU1.Xprime_smul_val, map_smul, Pi.smul_apply, map_smul, smul_comm]
  rw [hsum, hb1, ← smul_add, map_smul]

theorem FmuQ_eq_of_chart {a b : KWFmu387.FmuQ 0 KWFmu370.St (1 / 3) 0}
    (h : ∀ p ∈ KWMW268.Q0box 0, KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 a p =
      KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 b p) : a = b := by
  refine sub_eq_zero.mp (KWFprime255.FmuQ_eq_zero_of_chart (a - b) fun p hp => ?_)
  rw [map_sub, Pi.sub_apply, h p hp, sub_self]

theorem lphysFmuQ_add (x y : KWXprimeU1.Xprime) :
    lphysFmuQ (x + y) = lphysFmuQ x + lphysFmuQ y := by
  refine FmuQ_eq_of_chart fun p hp => ?_
  rw [map_add, Pi.add_apply, lphysFmuQ_chart (x + y) hp, lphysFmuQ_chart x hp,
    lphysFmuQ_chart y hp, lphysField_add x y hp]

theorem lphysFmuQ_smul (c : ℝ) (x : KWXprimeU1.Xprime) :
    lphysFmuQ (c • x) = c • lphysFmuQ x := by
  refine FmuQ_eq_of_chart fun p hp => ?_
  rw [map_smul, Pi.smul_apply, lphysFmuQ_chart (c • x) hp, lphysFmuQ_chart x hp,
    lphysField_smul c x hp]

/-- Contract 771 Unit U1a (`LPRIME-LIN`): the physical linear map
`LphysPer : KWXprimeU1.Xprime →ₗ[ℝ] KWGraph545.Fper540 0 0`. -/
noncomputable def LphysPer : KWXprimeU1.Xprime →ₗ[ℝ] KWGraph545.Fper540 0 0 where
  toFun x := ⟨lphysFmuQ x, lphys_hasPeriodicRep x⟩
  map_add' x y := Subtype.ext (lphysFmuQ_add x y)
  map_smul' c x := Subtype.ext (lphysFmuQ_smul c x)

/-- Contract 771 Unit U1a (`LPRIME-LIN`) chart value law on `Q0box 0`. -/
theorem lphys_chart :
    ∀ x : KWXprimeU1.Xprime, ∀ p ∈ KWMW268.Q0box 0,
      KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (LphysPer x).val p =
        Jop (∑ i : Fin 4, Mop i (fderiv ℝ (KWHmu396.Tq 0 0 x.val) p (Pi.single i 1)) +
          (p 3)⁻¹ • B1op (KWHmu396.Tq 0 0 x.val p)) := by
  intro x p hp
  exact lphysFmuQ_chart x hp

/-- Contract 771 Unit U1a (`LPRIME-LIN`): `FPred` clauses 1–3 (`FprimeCore255:22-25`) for `LphysPer x`. -/
theorem lphys_fpred_clauses123 (x : KWXprimeU1.Xprime) :
    ∃ f : Point → KWFmu370.St,
      ContinuousOn f KWMW272.Slab ∧
      KWGraph545.PeriodicInterior 0 f ∧
      Set.EqOn f (KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (LphysPer x).val) (KWMW268.Q0box 0) :=
  (LphysPer x).property

/-! ### 6. First Test `pp.fullNames` signature prints -/

set_option pp.fullNames true in
#check @KWXprimeU0.M
set_option pp.fullNames true in
#check @KWXprimeU0.B1
set_option pp.fullNames true in
#check @KWXprimeU0.flat
set_option pp.fullNames true in
#check @KWXprimeU1.Xprime
set_option pp.fullNames true in
#check @KWGraph545.Fper540
set_option pp.fullNames true in
#check @KWFprime255.FPred
set_option pp.fullNames true in
#check @Mop
set_option pp.fullNames true in
#check @B1op
set_option pp.fullNames true in
#check @J
set_option pp.fullNames true in
#check @Jop
set_option pp.fullNames true in
#check @LphysPer
set_option pp.fullNames true in
#check @lphys_chart
set_option pp.fullNames true in
#check @lphys_fpred_clauses123
set_option pp.fullNames true in
#check @lphys_c0bound
set_option pp.fullNames true in
#check @lphys_fmuSub_mem

end MWLitLprimePhysicalLinearMap772
