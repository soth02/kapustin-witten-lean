import Input2RealTemporalZeroAssembly048
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace ComplexInnerProductSpace RealInnerProductSpace
namespace Input2StaticOrthComplexWeakIdentity048
open KWSzaHtail258 KWSeamm280

noncomputable def realLin : CValue →ₗ[ℝ] CValue where
  toFun z := (WithLp.equiv 2 _).symm (fun rk => ((z rk).re : ℂ))
  map_add' z w := by ext rk; simp
  map_smul' c z := by ext rk; simp

noncomputable def imagLin : CValue →ₗ[ℝ] CValue where
  toFun z := (WithLp.equiv 2 _).symm (fun rk => ((z rk).im : ℂ))
  map_add' z w := by ext rk; simp
  map_smul' c z := by ext rk; simp

noncomputable def realCLM : CValue →L[ℝ] CValue := realLin.toContinuousLinearMap
noncomputable def imagCLM : CValue →L[ℝ] CValue := imagLin.toContinuousLinearMap

theorem projection_support (P : CValue →L[ℝ] CValue) (w : X3 → CValue) :
    tsupport (fun x => P (w x)) ⊆ tsupport w := by
  apply closure_mono
  intro x hx
  change P (w x) ≠ 0 at hx
  change w x ≠ 0
  intro hz
  exact hx (by rw [hz, map_zero])

theorem projection_test (P : CValue →L[ℝ] CValue) (w : X3 → CValue)
    (hw : KWHx608.Test603 w) : KWHx608.Test603 (fun x => P (w x)) := by
  refine ⟨P.contDiff.comp hw.1, ?_, (projection_support P w).trans hw.2.2⟩
  apply hw.2.1.mono'
  intro x hx
  exact projection_support P w (subset_closure hx)

noncomputable def realTest (w : KWHx612.testSpace) : KWHx612.testSpace :=
  ⟨fun x => realCLM (w.val x), projection_test realCLM w.val w.property⟩
noncomputable def imagTest (w : KWHx612.testSpace) : KWHx612.testSpace :=
  ⟨fun x => imagCLM (w.val x), projection_test imagCLM w.val w.property⟩

theorem realTest_real (w : KWHx612.testSpace) :
    ∀ x rk, ((realTest w).val x rk).im = 0 := by intro x rk; rfl
theorem imagTest_real (w : KWHx612.testSpace) :
    ∀ x rk, ((imagTest w).val x rk).im = 0 := by intro x rk; rfl

theorem test_decomposition (w : KWHx612.testSpace) :
    w = realTest w + Complex.I • imagTest w := by
  apply Subtype.ext
  funext x
  ext rk
  change w.val x rk = ((w.val x rk).re : ℂ) + Complex.I * ((w.val x rk).im : ℂ)
  apply Complex.ext <;> simp

theorem weak_integrable_and_eq_zero (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (f : KWA3OutputL2.OutputL2)
    (hf : KWSzaD7251.StaticOrth d hs f)
    (v : (KWHx644.T_d d hs).domain) (phi : ℝ → ℝ)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) :
    Integrable (fun t => @Inner.inner ℂ (Carrier muX) _
      ((repOf muX KWJPrime345.Jp f : ℝ → Carrier muX) t)
      (((deriv phi t : ℝ) : ℂ) • (v : Carrier muX) +
        (phi t : ℂ) • KWHx644.T_d d hs v)) ∧
    (∫ t, @Inner.inner ℂ (Carrier muX) _
      ((repOf muX KWJPrime345.Jp f : ℝ → Carrier muX) t)
      (((deriv phi t : ℝ) : ℂ) • (v : Carrier muX) +
        (phi t : ℂ) • KWHx644.T_d d hs v)) = 0 := by
  let w := KWHx644.testEquiv.symm v
  let r := realTest w
  let s := imagTest w
  let a := KWHx644.testEquiv r
  let b := KWHx644.testEquiv s
  let G : ℝ → Carrier muX := repOf muX KWJPrime345.Jp f
  let Lr : ℝ → ℂ := fun t => ⟪G t,
    ((deriv phi t : ℝ) : ℂ) • (a : Carrier muX) + (phi t : ℂ) • KWHx644.T_d d hs a⟫_ℂ
  let Ls : ℝ → ℂ := fun t => ⟪G t,
    ((deriv phi t : ℝ) : ℂ) • (b : Carrier muX) + (phi t : ℂ) • KWHx644.T_d d hs b⟫_ℂ
  have hr : Integrable Lr ∧ (∫ t, Lr t) = 0 :=
    Input2RealTemporalZeroAssembly048.original d hs f hf phi hphi hc r (realTest_real w)
  have hi : Integrable Ls ∧ (∫ t, Ls t) = 0 :=
    Input2RealTemporalZeroAssembly048.original d hs f hf phi hphi hc s (imagTest_real w)
  have hv : v = a + Complex.I • b := by
    calc
      v = KWHx644.testEquiv w := (KWHx644.testEquiv.apply_symm_apply v).symm
      _ = a + Complex.I • b := by rw [test_decomposition w, map_add, map_smul]
  have hTa : KWHx644.T_d d hs (a + Complex.I • b) =
      KWHx644.T_d d hs a + Complex.I • KWHx644.T_d d hs b := by
    change (KWHx644.T_d d hs).toFun (a + Complex.I • b) = _
    rw [map_add, map_smul]
    rfl
  have hsplit : (fun t => ⟪G t, ((deriv phi t : ℝ) : ℂ) • (v : Carrier muX) +
      (phi t : ℂ) • KWHx644.T_d d hs v⟫_ℂ) = (fun t => Lr t + Complex.I * Ls t) := by
    funext t
    rw [hv, hTa]
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, smul_add]
    rw [smul_comm ((deriv phi t : ℝ) : ℂ) Complex.I,
      smul_comm (phi t : ℂ) Complex.I]
    rw [add_add_add_comm, ← smul_add, inner_add_right, inner_smul_right]
  change Integrable (fun t => ⟪G t, _⟫_ℂ) ∧ (∫ t, ⟪G t, _⟫_ℂ) = 0
  rw [hsplit]
  refine ⟨hr.1.add (hi.1.const_mul Complex.I), ?_⟩
  rw [integral_add hr.1 (hi.1.const_mul Complex.I), integral_const_mul, hr.2, hi.2]
  simp

theorem weak_eq_of_staticOrth (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (f : KWA3OutputL2.OutputL2)
    (hf : KWSzaD7251.StaticOrth d hs f) :
    ∀ v : (KWHx644.T_d d hs).domain, ∀ phi : ℝ → ℝ,
    ContDiff ℝ ∞ phi → HasCompactSupport phi →
    ∫ t, @Inner.inner ℂ (KWSzaHtail258.Carrier KWSeamm280.muX) _
      ((KWSzaHtail258.repOf KWSeamm280.muX KWJPrime345.Jp f :
        ℝ → KWSzaHtail258.Carrier KWSeamm280.muX) t)
      (((deriv phi t : ℝ) : ℂ) • (v : KWSzaHtail258.Carrier KWSeamm280.muX) +
        ((phi t : ℝ) : ℂ) • KWHx644.T_d d hs v) = 0 :=
  fun v phi hphi hc => (weak_integrable_and_eq_zero d hs f hf v phi hphi hc).2

end Input2StaticOrthComplexWeakIdentity048
