import MWLitLprimePhysicalLinearMap772

set_option autoImplicit false

/-!
# MWLitLprimeCLM775 (Contract 771 Unit U1b: `LPRIME-CLM`)

Target `MW-LIT-D23-U1B-LPRIME-CLM-775-Lean` (branch `mwlit-u1b-775-d6d2c8`).
At `(k, mu, gamma) = (0, 0, 1/3)`, period `6`, `rho y = y`, on the accepted U1a objects
`MWLitLprimePhysicalLinearMap772.{LphysPer, Mop, B1op, Jop}`, the 295 norm on `KWXprimeU1.Xprime`
and the 257 norm on `KWFprime255.Fprime`:
1. the constant-map estimate `NN (A ∘ F) ≤ ‖A‖ * NN F` for `A : St →L[ℝ] St` (sup fibre operator norm);
2. `lphys_mem` (`FPred` clause 4 assembled from U1a `lphys_rho_weighted`);
3. `Lprime := LinearMap.mkContinuous`, `lprime_val`, and `lprime_norm_le` with the literal constant
   `C_L = ‖toCLM (Jop ∘ₗ B1op)‖ + ∑ i, ‖toCLM (Jop ∘ₗ Mop i)‖`.
-/

noncomputable section

namespace MWLitLprimeCLM775

open Set
open scoped BigOperators
open KWTargetPerturbation KWFprime255 MWLitLprimePhysicalLinearMap772

/-! ### 0. The norm instances used (unchanged 295 / 257 structures) -/

theorem xprime_instance_295 :
    (inferInstance : NormedAddCommGroup KWXprimeU1.Xprime) =
      KWXprimeNorm295.instNormedAddCommGroupXprime := rfl

theorem fprime_instance_257 :
    (inferInstance : NormedAddCommGroup KWFprime255.Fprime) =
      KWFprime257.instNormedAddCommGroupFprime := rfl

theorem xprime_norm_formula (x : KWXprimeU1.Xprime) : ‖x‖ = KWXprimeCore292.Nx x := rfl

theorem fprime_norm_formula (q : KWFprime255.Fprime) : ‖q‖ = KWFprime255.Nf q := rfl

/-! ### 1. Constant-map estimate for the sup fibre operator norm -/

theorem VSet_clm_ub (A : KWFmu370.St →L[ℝ] KWFmu370.St) {F : Point → KWFmu370.St}
    (hF : BddAbove (VSet F)) :
    ‖A‖ * sSup (VSet F) ∈ upperBounds (VSet (fun p => A (F p))) := by
  rintro r (rfl | ⟨p, hp, rfl⟩)
  · exact mul_nonneg (norm_nonneg _) (sSup_VSet_nonneg hF)
  · show ‖A (F p)‖ ≤ ‖A‖ * sSup (VSet F)
    exact (A.le_opNorm (F p)).trans (mul_le_mul_of_nonneg_left
      (le_csSup hF (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)) (norm_nonneg _))

theorem HSet_clm_ub (A : KWFmu370.St →L[ℝ] KWFmu370.St) {F : Point → KWFmu370.St}
    (hF : BddAbove (HSet F)) :
    ‖A‖ * sSup (HSet F) ∈ upperBounds (HSet (fun p => A (F p))) := by
  rintro r (rfl | ⟨p, hp, p', hp', hd0, hd, rfl⟩)
  · exact mul_nonneg (norm_nonneg _) (sSup_HSet_nonneg hF)
  · have hpos : 0 < (dist p p' / p 3) ^ (1/3 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos hd0 (pos3 hp)) _
    have hn : ‖A (F p) - A (F p')‖ ≤ ‖A‖ * ‖F p - F p'‖ := by
      rw [← map_sub]; exact A.le_opNorm _
    show ‖A (F p) - A (F p')‖ / (dist p p' / p 3) ^ (1/3 : ℝ) ≤ ‖A‖ * sSup (HSet F)
    calc ‖A (F p) - A (F p')‖ / (dist p p' / p 3) ^ (1/3 : ℝ)
        ≤ (‖A‖ * ‖F p - F p'‖) / (dist p p' / p 3) ^ (1/3 : ℝ) :=
          div_le_div_of_nonneg_right hn hpos.le
      _ = ‖A‖ * (‖F p - F p'‖ / (dist p p' / p 3) ^ (1/3 : ℝ)) := mul_div_assoc _ _ _
      _ ≤ ‖A‖ * sSup (HSet F) := mul_le_mul_of_nonneg_left
          (le_csSup hF (Set.mem_insert_of_mem _ ⟨p, hp, p', hp', hd0, hd, rfl⟩)) (norm_nonneg _)

/-- The constant-map estimate `NN (A ∘ F) ≤ ‖A‖ * NN F` (771 U1b binder (ii), 338 C4). -/
theorem NN_clm_le (A : KWFmu370.St →L[ℝ] KWFmu370.St) {F : Point → KWFmu370.St}
    (hF : BddAbove (VSet F) ∧ BddAbove (HSet F)) :
    NN (fun p => A (F p)) ≤ ‖A‖ * NN F := by
  have h1 : sSup (VSet (fun p => A (F p))) ≤ ‖A‖ * sSup (VSet F) :=
    csSup_le (Set.insert_nonempty _ _) (VSet_clm_ub A hF.1)
  have h2 : sSup (HSet (fun p => A (F p))) ≤ ‖A‖ * sSup (HSet F) :=
    csSup_le (Set.insert_nonempty _ _) (HSet_clm_ub A hF.2)
  unfold NN; rw [mul_add]; linarith

/-- `RhoBound` is carried through a fibre continuous linear map with constant `‖A‖ * C`. -/
theorem rho_clm (A : KWFmu370.St →L[ℝ] KWFmu370.St) {C : ℝ} {F : Point → KWFmu370.St}
    (hF : RhoBound C F) : RhoBound (‖A‖ * C) (fun p => A (F p)) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hd => ?_⟩
  · show ‖A (F p)‖ ≤ ‖A‖ * C
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hF.1 p hp) (norm_nonneg _))
  · show ‖A (F p) - A (F q)‖ ≤ ‖A‖ * C * (dist p q / p 3) ^ (1/3 : ℝ)
    rw [← map_sub, mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hF.2 p hp q hq hd) (norm_nonneg _))

/-- `RhoBound` of a pointwise sum. -/
theorem rho_add {C D : ℝ} {F G : Point → KWFmu370.St} (hF : RhoBound C F) (hG : RhoBound D G) :
    RhoBound (C + D) (fun p => F p + G p) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hd => ?_⟩
  · show ‖F p + G p‖ ≤ C + D
    exact (norm_add_le _ _).trans (add_le_add (hF.1 p hp) (hG.1 p hp))
  · show ‖F p + G p - (F q + G q)‖ ≤ (C + D) * (dist p q / p 3) ^ (1/3 : ℝ)
    have h1 := hF.2 p hp q hq hd
    have h2 := hG.2 p hp q hq hd
    calc ‖F p + G p - (F q + G q)‖ = ‖(F p - F q) + (G p - G q)‖ := by congr 1; abel
      _ ≤ ‖F p - F q‖ + ‖G p - G q‖ := norm_add_le _ _
      _ ≤ C * (dist p q / p 3) ^ (1/3 : ℝ) + D * (dist p q / p 3) ^ (1/3 : ℝ) := add_le_add h1 h2
      _ = (C + D) * (dist p q / p 3) ^ (1/3 : ℝ) := by ring

theorem bdd_of_rho {C : ℝ} {F : Point → KWFmu370.St} (hC : 0 ≤ C) (h : RhoBound C F) :
    BddAbove (VSet F) ∧ BddAbove (HSet F) :=
  ⟨VSet_bdd hC h, HSet_bdd hC h⟩

/-- Pointwise triangle inequality for `NN` under `RhoBound` hypotheses. -/
theorem NN_add_rho {C D : ℝ} {F G : Point → KWFmu370.St} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : RhoBound C F) (hG : RhoBound D G) :
    NN (fun p => F p + G p) ≤ NN F + NN G :=
  KWXprimeNorm295.NN_add_le (bdd_of_rho hC hF) (bdd_of_rho hD hG)

/-! ### 2. `FPred` membership (clause 4 from U1a `lphys_rho_weighted`) -/

/-- Contract 771 Unit U1b: every output of `LphysPer` lies in `Fprime`. -/
theorem lphys_mem : ∀ x, KWFprime255.FPred (LphysPer x) := by
  intro x
  obtain ⟨f, hf, hper, heq⟩ := lphys_fpred_clauses123 x
  obtain ⟨C, hC, hRho⟩ := lphys_rho_weighted x
  refine ⟨f, hf, hper, heq, C, hC, KWXprimeU1.RhoBound_congr ?_ hRho⟩
  intro p hp
  show p 3 • lphysField x p = p 3 • f p
  rw [heq hp, lphys_chart x p hp, lphysField]

/-! ### 3. The constant `C_L` and the bound -/

/-- The induced fibre maps `St →L[ℝ] St` of `Jop ∘ₗ Mop i` and `Jop ∘ₗ B1op`. -/
noncomputable def JMc (i : Fin 4) : KWFmu370.St →L[ℝ] KWFmu370.St :=
  LinearMap.toContinuousLinearMap (Jop ∘ₗ Mop i)

noncomputable def JBc : KWFmu370.St →L[ℝ] KWFmu370.St :=
  LinearMap.toContinuousLinearMap (Jop ∘ₗ B1op)

/-- The binding constant of 771 U1b (operator norms under the sup fibre norm, 338 C4). -/
noncomputable def C_L : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Jop ∘ₗ B1op)‖ +
    ∑ i, ‖LinearMap.toContinuousLinearMap (Jop ∘ₗ Mop i)‖

theorem C_L_eq : C_L = ‖JBc‖ + ∑ i, ‖JMc i‖ := rfl

theorem weighted_eq (x : KWXprimeU1.Xprime) (p : Point) :
    lphysWeighted x p =
      JMc 0 (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) 0 p) +
      JMc 1 (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) 1 p) +
      JMc 2 (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) 2 p) +
      JMc 3 (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) 3 p) +
      JBc (KWHmu396.Tq 0 0 x.val p) := by
  simp only [lphysWeighted, map_add, map_sum, Fin.sum_univ_four, JMc, JBc,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]

theorem five_le {a0 a1 a2 a3 b n0 n1 n2 n3 m : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (ha3 : 0 ≤ a3) (hb : 0 ≤ b) (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn2 : 0 ≤ n2) (hn3 : 0 ≤ n3)
    (hm : 0 ≤ m) :
    a0 * n0 + a1 * n1 + a2 * n2 + a3 * n3 + b * m ≤
      (b + (a0 + a1 + a2 + a3)) * (m + (n0 + n1 + n2 + n3)) := by
  have e0 := mul_le_mul_of_nonneg_left (show n0 ≤ m + (n0 + n1 + n2 + n3) by linarith) ha0
  have e1 := mul_le_mul_of_nonneg_left (show n1 ≤ m + (n0 + n1 + n2 + n3) by linarith) ha1
  have e2 := mul_le_mul_of_nonneg_left (show n2 ≤ m + (n0 + n1 + n2 + n3) by linarith) ha2
  have e3 := mul_le_mul_of_nonneg_left (show n3 ≤ m + (n0 + n1 + n2 + n3) by linarith) ha3
  have eb := mul_le_mul_of_nonneg_left (show m ≤ m + (n0 + n1 + n2 + n3) by linarith) hb
  nlinarith [e0, e1, e2, e3, eb]

theorem NN_nonneg_of_rho {C : ℝ} {F : Point → KWFmu370.St} (hC : 0 ≤ C) (h : RhoBound C F) :
    0 ≤ NN F :=
  add_nonneg (sSup_VSet_nonneg (VSet_bdd hC h)) (sSup_HSet_nonneg (HSet_bdd hC h))

/-- The weighted output field has `NN` at most `C_L * ‖x‖`. -/
theorem NN_weighted_le (x : KWXprimeU1.Xprime) : NN (lphysWeighted x) ≤ C_L * ‖x‖ := by
  obtain ⟨C, hC, h0, hD⟩ := KWXprimeCore292.rho_val x
  set T := KWHmu396.Tq 0 0 x.val with hT
  set R := KWXprimeU1.RhoD T with hR
  have hw : lphysWeighted x = fun p =>
      JMc 0 (R 0 p) + JMc 1 (R 1 p) + JMc 2 (R 2 p) + JMc 3 (R 3 p) + JBc (T p) :=
    funext (weighted_eq x)
  have hnC : ∀ (A : KWFmu370.St →L[ℝ] KWFmu370.St), 0 ≤ ‖A‖ * C :=
    fun A => mul_nonneg (norm_nonneg _) hC
  have r0 := rho_clm (JMc 0) (hD 0)
  have r1 := rho_clm (JMc 1) (hD 1)
  have r2 := rho_clm (JMc 2) (hD 2)
  have r3 := rho_clm (JMc 3) (hD 3)
  have rb := rho_clm JBc h0
  have r01 := rho_add r0 r1
  have r012 := rho_add r01 r2
  have r0123 := rho_add r012 r3
  have s1 := NN_add_rho (add_nonneg (add_nonneg (add_nonneg (hnC _) (hnC _)) (hnC _)) (hnC _))
    (hnC _) r0123 rb
  have s2 := NN_add_rho (add_nonneg (add_nonneg (hnC _) (hnC _)) (hnC _)) (hnC _) r012 r3
  have s3 := NN_add_rho (add_nonneg (hnC _) (hnC _)) (hnC _) r01 r2
  have s4 := NN_add_rho (hnC _) (hnC _) r0 r1
  have c0 := NN_clm_le (JMc 0) (bdd_of_rho hC (hD 0))
  have c1 := NN_clm_le (JMc 1) (bdd_of_rho hC (hD 1))
  have c2 := NN_clm_le (JMc 2) (bdd_of_rho hC (hD 2))
  have c3 := NN_clm_le (JMc 3) (bdd_of_rho hC (hD 3))
  have cb := NN_clm_le JBc (bdd_of_rho hC h0)
  have hx : ‖x‖ = NN T + (NN (R 0) + NN (R 1) + NN (R 2) + NN (R 3)) := by
    rw [xprime_norm_formula, KWXprimeCore292.Nx, Fin.sum_univ_four]
  have hfin := five_le (norm_nonneg (JMc 0)) (norm_nonneg (JMc 1)) (norm_nonneg (JMc 2))
    (norm_nonneg (JMc 3)) (norm_nonneg JBc) (NN_nonneg_of_rho hC (hD 0))
    (NN_nonneg_of_rho hC (hD 1)) (NN_nonneg_of_rho hC (hD 2)) (NN_nonneg_of_rho hC (hD 3))
    (NN_nonneg_of_rho hC h0)
  rw [hw, hx, C_L_eq, Fin.sum_univ_four]
  linarith

/-! ### 4. `Lprime` -/

/-- The linear map `Xprime →ₗ[ℝ] Fprime` underlying `Lprime`. -/
noncomputable def LprimeLin : KWXprimeU1.Xprime →ₗ[ℝ] KWFprime255.Fprime where
  toFun x := ⟨LphysPer x, lphys_mem x⟩
  map_add' x y := Subtype.ext (map_add LphysPer x y)
  map_smul' c x := Subtype.ext (map_smul LphysPer c x)

theorem LprimeLin_val (x : KWXprimeU1.Xprime) : (LprimeLin x).val = LphysPer x := rfl

/-- `‖LprimeLin x‖ = NN (lphysWeighted x)`: the 257 norm read on the open cell. -/
theorem norm_LprimeLin (x : KWXprimeU1.Xprime) : ‖LprimeLin x‖ = NN (lphysWeighted x) := by
  rw [fprime_norm_formula, Nf]
  apply NN_congr
  intro p hp
  show p 3 • KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (LphysPer x).val p = lphysWeighted x p
  rw [lphys_chart x p hp, ← lphysField]
  exact smul_lphysField_eq_weighted x hp

theorem LprimeLin_bound (x : KWXprimeU1.Xprime) : ‖LprimeLin x‖ ≤ C_L * ‖x‖ := by
  rw [norm_LprimeLin]; exact NN_weighted_le x

/-- Contract 771 Unit U1b (`LPRIME-CLM`): the bounded map, built by `LinearMap.mkContinuous`. -/
noncomputable def Lprime : KWXprimeU1.Xprime →L[ℝ] KWFprime255.Fprime :=
  LinearMap.mkContinuous LprimeLin C_L LprimeLin_bound

theorem lprime_val : ∀ x, (Lprime x).val = LphysPer x := fun _ => rfl

/-- Contract 771 Unit U1b (`LPRIME-CLM`): the bound with the binding constant `C_L`. -/
theorem lprime_norm_le : ∀ x, ‖Lprime x‖ ≤ C_L * ‖x‖ := fun x => LprimeLin_bound x

/-! ### 5. Frozen-statement prints -/

set_option pp.fullNames true in
#check @lphys_mem
set_option pp.fullNames true in
#check @Lprime
set_option pp.fullNames true in
#check @lprime_val
set_option pp.fullNames true in
#check @lprime_norm_le
set_option pp.fullNames true in
#print C_L

end MWLitLprimeCLM775
