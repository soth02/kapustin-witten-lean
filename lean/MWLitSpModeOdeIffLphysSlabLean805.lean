import MWLitSpModeContract784
import MWLitSpModeOdeIffLphysSlabLean805Mat

set_option autoImplicit false
noncomputable section
namespace MWLitSpModeOdeIffLphysSlabLean805
open Set Filter MeasureTheory
open scoped Topology
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545 MWLitSpModeContract784
open scoped Matrix

/-! Job mwlit-m2blean-805-9d9f31: Lean twin of the accepted M2b mathematics (review
mwlit-m2bode-792-1e0024, PROOF.md §3-§4 route only), proved from the literal 784/772/XprimeU0/Carriers268
definitions. No 784 theorem is used. -/

theorem flat_Mop (i : Fin 4) (x : KWFmu370.St) :
    KWXprimeU0.flat (MWLitLprimePhysicalLinearMap772.Mop i x) =
      cast24 (KWXprimeU0.M i) *ᵥ KWXprimeU0.flat x := by
  simp only [MWLitLprimePhysicalLinearMap772.Mop, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, cast24]

theorem flat_B1op (x : KWFmu370.St) :
    KWXprimeU0.flat (MWLitLprimePhysicalLinearMap772.B1op x) =
      cast24 KWXprimeU0.B1 *ᵥ KWXprimeU0.flat x := by
  simp only [MWLitLprimePhysicalLinearMap772.B1op, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, cast24]

theorem phase_hasFDerivAt (n : Fin 3 → ℤ) (p : Point) :
    HasFDerivAt (phase n)
      (∑ j : Fin 3, xi n j • (ContinuousLinearMap.proj j.castSucc : Point →L[ℝ] ℝ)) p := by
  have h : phase n = fun q : Point => ∑ j : Fin 3, xi n j * q j.castSucc := rfl
  rw [h]
  exact HasFDerivAt.sum fun j _ => (hasFDerivAt_apply (𝕜 := ℝ) j.castSucc p).const_mul (xi n j)

theorem profile_hasFDerivAt (w : ℝ → ModeState) (p : Point) (hwp : DifferentiableAt ℝ w (p 3)) :
    HasFDerivAt (fun q : Point => w (q 3))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv w (p 3))).comp
        (ContinuousLinearMap.proj 3 : Point →L[ℝ] ℝ)) p :=
  hwp.hasDerivAt.hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) 3 p)

theorem flat_fderiv_embed (n : Fin 3 → ℤ) (w : ℝ → ModeState) (p : Point)
    (hwp : DifferentiableAt ℝ w (p 3)) (i : Fin 4) :
    KWXprimeU0.flat (fderiv ℝ (embedModeProfile n w) p (Pi.single i 1)) =
      (Real.cos (phase n p) * (Pi.single i (1 : ℝ) : Point) 3) • deriv w (p 3) 0
        + (-Real.sin (phase n p) * ∑ j : Fin 3, xi n j * (Pi.single i (1 : ℝ) : Point) j.castSucc)
          • w (p 3) 0
        + (Real.sin (phase n p) * (Pi.single i (1 : ℝ) : Point) 3) • deriv w (p 3) 1
        + (Real.cos (phase n p) * ∑ j : Fin 3, xi n j * (Pi.single i (1 : ℝ) : Point) j.castSucc)
          • w (p 3) 1 := by
  have hφ := phase_hasFDerivAt n p
  have hW := profile_hasFDerivAt w p hwp
  have hv := (hφ.cos.smul (hasFDerivAt_pi'.1 hW 0)).add (hφ.sin.smul (hasFDerivAt_pi'.1 hW 1))
  have hU := (LinearMap.toContinuousLinearMap
    (KWXprimeU0.flat.symm : (Fin 24 → ℝ) →ₗ[ℝ] KWFmu370.St)).hasFDerivAt.comp p hv
  have hE : embedModeProfile n w = (LinearMap.toContinuousLinearMap
      (KWXprimeU0.flat.symm : (Fin 24 → ℝ) →ₗ[ℝ] KWFmu370.St)) ∘
      (fun q : Point => Real.cos (phase n q) • w (q 3) 0 + Real.sin (phase n q) • w (q 3) 1) := rfl
  rw [hE, hU.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_eq_mul,
    Pi.add_apply]
  module

theorem ite_False' {h : Decidable False} (a b : ℝ) : @ite ℝ False h a b = b :=
  match h with
  | isFalse _ => rfl
  | isTrue q => q.elim

theorem ite_True' {h : Decidable True} (a b : ℝ) : @ite ℝ True h a b = a :=
  match h with
  | isTrue _ => rfl
  | isFalse q => (q trivial).elim

theorem castSucc_zero' : Fin.castSucc (0 : Fin 3) = (0 : Fin 4) := rfl
theorem castSucc_one' : Fin.castSucc (1 : Fin 3) = (1 : Fin 4) := rfl
theorem castSucc_two' : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl

/-- Residual (b): the pointwise residual identity, `R` the literal ODE residual. -/
theorem residual_identity (n : Fin 3 → ℤ) (w g : ℝ → ModeState) (p : Point)
    (hwp : DifferentiableAt ℝ w (p 3)) :
    KWXprimeU0.flat (MWLitLprimePhysicalLinearMap772.lphysSlab (embedModeProfile n w) p -
        MWLitLprimePhysicalLinearMap772.Jop (embedModeProfile n g p)) =
      Real.cos (phase n p) • (cast24 (KWXprimeU0.M 3) *ᵥ
          (deriv w (p 3) - (((p 3)⁻¹ • Amode + Hmode n) (w (p 3)) + M3Tmode (g (p 3)))) 0) +
        Real.sin (phase n p) • (cast24 (KWXprimeU0.M 3) *ᵥ
          (deriv w (p 3) - (((p 3)⁻¹ • Amode + Hmode n) (w (p 3)) + M3Tmode (g (p 3)))) 1) := by
  simp only [MWLitLprimePhysicalLinearMap772.lphysSlab, MWLitLprimePhysicalLinearMap772.Jop_apply,
    map_sub, map_add, map_sum, map_smul, flat_Mop, flat_B1op, flat_fderiv_embed n w p hwp]
  simp (config := {decide := true}) only [embedModeProfile, LinearEquiv.apply_symm_apply,
    Fin.sum_univ_four, Fin.sum_univ_three,
    Pi.single_apply, castSucc_zero', castSucc_one', castSucc_two',
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Amode, M3Tmode, Hmode, slotMat, slotLin, LinearMap.coe_toContinuousLinearMap',
    LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, LinearMap.neg_apply,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_neg,
    M3_mulVec_Acoord, M3_mulVec_M3T, M3_mulVec_Kmat, ite_False', ite_True']
  module

theorem slab_point (n : Fin 3 → ℤ) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 4) (x : Fin 3 → ℝ)
    (hx : ∀ j : Fin 3, -KWMW268.a 0 < x j ∧ x j < KWMW268.a 0) :
    ∃ p : Point, p ∈ KWMW268.Q0box 0 ∧ p 3 = y ∧ phase n p = ∑ j : Fin 3, xi n j * x j := by
  have h3 : (Fin.snoc (α := fun _ => ℝ) x y : Point) 3 = y := Fin.snoc_last (α := fun _ => ℝ) (p := x) y
  refine ⟨Fin.snoc (α := fun _ => ℝ) x y, ?_, h3, ?_⟩
  · simp only [KWMW268.Q0box, Set.mem_setOf_eq, h3]
    refine ⟨fun j => ?_, hy.1, hy.2⟩
    simpa only [Fin.snoc_castSucc] using hx j
  · simp only [phase, Fin.snoc_castSucc]

-- Header copied byte for byte from work/parallel-kw/mwlit-spmodefix-784-3b9402/src/MWLitSpModeContract784.lean:98-104 (sha256 e1926e1f...); only the namespace is new.
theorem mode_ode_iff_lphys_slab (n : Fin 3 → ℤ) (w g : ℝ → ModeState)
    (hwa : ModeAdmissible n w) (hga : ModeAdmissible n g)
    (hw : ∀ y ∈ Ioo (0 : ℝ) 4, DifferentiableAt ℝ w y) :
    (∀ y ∈ Ioo (0 : ℝ) 4, deriv w y = (y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y)) ↔
    (∀ p ∈ KWMW268.Q0box 0,
      MWLitLprimePhysicalLinearMap772.lphysSlab (embedModeProfile n w) p =
        MWLitLprimePhysicalLinearMap772.Jop (embedModeProfile n g p)) := by
  constructor
  · intro hode p hp
    have hy : p 3 ∈ Ioo (0 : ℝ) 4 := ⟨hp.2.1, hp.2.2⟩
    have h := residual_identity n w g p (hw _ hy)
    rw [sub_eq_zero.2 (hode _ hy)] at h
    simp only [Pi.zero_apply, Matrix.mulVec_zero, smul_zero, add_zero] at h
    exact sub_eq_zero.1 (KWXprimeU0.flat.injective (h.trans (map_zero KWXprimeU0.flat).symm))
  · intro hslab y hy
    have hres : ∀ x : Fin 3 → ℝ, (∀ j : Fin 3, -KWMW268.a 0 < x j ∧ x j < KWMW268.a 0) →
        Real.cos (∑ j : Fin 3, xi n j * x j) • (cast24 (KWXprimeU0.M 3) *ᵥ
          (deriv w y - ((y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y))) 0) +
        Real.sin (∑ j : Fin 3, xi n j * x j) • (cast24 (KWXprimeU0.M 3) *ᵥ
          (deriv w y - ((y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y))) 1) = 0 := by
      intro x hx
      obtain ⟨p, hp, hp3, hph⟩ := slab_point n y hy x hx
      have h := residual_identity n w g p (by rw [hp3]; exact hw y hy)
      rw [sub_eq_zero.2 (hslab p hp), map_zero, hp3, hph] at h
      exact h.symm
    generalize hRdef : deriv w y - ((y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y)) = R at hres
    have hx0 : ∀ j : Fin 3, -KWMW268.a 0 < (0 : Fin 3 → ℝ) j ∧ (0 : Fin 3 → ℝ) j < KWMW268.a 0 := by
      intro j
      simp only [Pi.zero_apply, KWMW268.a, Nat.cast_zero, zero_add]
      constructor <;> norm_num
    have h0 := hres 0 hx0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Real.cos_zero, Real.sin_zero, one_smul,
      zero_smul, add_zero] at h0
    have hR0 : R 0 = 0 := M3_mulVec_eq_zero h0
    have hR1 : R 1 = 0 := by
      by_cases hn : n = 0
      · have hw1 : ∀ t, w t 1 = 0 := hwa hn
        have hg1 : ∀ t, g t 1 = 0 := hga hn
        have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 24 → ℝ) 1).hasFDerivAt.comp_hasDerivAt
          y (hw y hy).hasDerivAt
        have hc : (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 24 → ℝ) 1) ∘ w) =
            fun _ => (0 : Fin 24 → ℝ) := funext fun t => hw1 t
        rw [hc] at hd
        have hd0 : deriv w y 1 = 0 := hd.unique (hasDerivAt_const y 0)
        rw [← hRdef]
        subst hn
        simp only [Pi.sub_apply, Pi.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          Pi.smul_apply, Amode, M3Tmode, Hmode, slotMat, slotLin, LinearMap.coe_toContinuousLinearMap',
          LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply,
          Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero, LinearMap.zero_apply, hd0, hw1, hg1,
          Kmat, xi, Pi.zero_apply, Int.cast_zero,
          mul_zero, zero_smul, Finset.sum_const_zero, Matrix.mulVec_zero, Matrix.zero_mulVec, smul_zero,
          add_zero, sub_zero]
      · obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hn
        have hm : (1 : ℝ) ≤ |(n j0 : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hj0
        have hm0 : (n j0 : ℝ) ≠ 0 := by exact_mod_cast hj0
        have hta : |3 / (2 * (n j0 : ℝ))| < 3 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2),
            div_lt_iff₀ (by linarith)]
          linarith
        have hx : ∀ j : Fin 3, -KWMW268.a 0 < (Pi.single j0 (3 / (2 * (n j0 : ℝ))) : Fin 3 → ℝ) j ∧
            (Pi.single j0 (3 / (2 * (n j0 : ℝ))) : Fin 3 → ℝ) j < KWMW268.a 0 := by
          intro j
          simp only [KWMW268.a, Nat.cast_zero, zero_add]
          by_cases hj : j = j0
          · subst hj
            rw [Pi.single_eq_same]
            exact abs_lt.1 hta
          · rw [Pi.single_eq_of_ne hj]
            constructor <;> norm_num
        have h1 := hres _ hx
        have hph : ∑ j : Fin 3, xi n j * (Pi.single j0 (3 / (2 * (n j0 : ℝ))) : Fin 3 → ℝ) j = Real.pi / 2 := by
          rw [Finset.sum_eq_single j0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
            (fun h => absurd (Finset.mem_univ j0) h)]
          rw [Pi.single_eq_same, xi]
          field_simp
          ring
        rw [hph, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add, one_smul] at h1
        exact M3_mulVec_eq_zero h1
    rw [← sub_eq_zero, hRdef]
    funext s
    fin_cases s
    · exact hR0
    · exact hR1

end MWLitSpModeOdeIffLphysSlabLean805
