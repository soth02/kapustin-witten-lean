import Input2AngularFullActionLinearity336

/-! HD-5 (coefficient continuity, zero-order part).
The literal `complexPot` is a sum of five fixed ℂ-linear maps on the finite-dimensional
`CValue`, weighted by the real coefficients `n 0, n 1, g2, h*p, h*q` (closed rows of 972).
Hence `(x, z) ↦ complexPot (x.1) ((x.1 2)⁻¹ + x.1 2) ((x.1 2)⁻¹) (x.1 0) (x.1 1) z` is
continuous on every set where `x ↦ (x.1 2)⁻¹` is continuous, in particular on
`{x.1 2 ≠ 0}`.  No analytic premise; Lean's totalized inverse is kept literally. -/

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2PotContinuity581

/-- Five-coefficient split of the literal real potential (from the closed rows of 972). -/
theorem reconstructedPotential_split (a b g2 h p q : ℝ)
    (w : Fin 8 → KWStaticKWAlgebra.Vec) :
    KWA3TransverseSymmetry.reconstructedPotential ![a, b, g2] h p q w =
      a • KWA3TransverseSymmetry.reconstructedPotential ![1, 0, 0] 0 0 0 w +
      b • KWA3TransverseSymmetry.reconstructedPotential ![0, 1, 0] 0 0 0 w +
      g2 • KWA3TransverseSymmetry.reconstructedPotential ![0, 0, 1] 0 0 0 w +
      (h * p) • KWA3TransverseSymmetry.reconstructedPotential ![0, 0, 0] 1 1 0 w +
      (h * q) • KWA3TransverseSymmetry.reconstructedPotential ![0, 0, 0] 1 0 1 w := by
  funext r k
  fin_cases r <;> fin_cases k <;>
    simp [Input2ChargeOnePotentialClifford269.pot_closed_row0,
      Input2ChargeOnePotentialClifford269.pot_closed_row1,
      Input2ChargeOnePotentialClifford269.pot_closed_row2,
      Input2ChargeOnePotentialClifford269.pot_closed_row3,
      Input2ChargeOnePotentialClifford269.pot_closed_row4,
      Input2ChargeOnePotentialClifford269.pot_closed_row5,
      Input2ChargeOnePotentialClifford269.pot_closed_row6,
      Input2ChargeOnePotentialClifford269.pot_closed_row7] <;>
    ring

/-- Unit-coefficient pieces of `complexPot` (coefficient `n 0`). -/
noncomputable def V1 : CValue → CValue :=
  Input2ChargeOnePotentialClifford269.complexPot ![1, 0, 0] 0 0 0 0
/-- coefficient `n 1` -/
noncomputable def V2 : CValue → CValue :=
  Input2ChargeOnePotentialClifford269.complexPot ![0, 1, 0] 0 0 0 0
/-- coefficient `g2` -/
noncomputable def V3 : CValue → CValue :=
  Input2ChargeOnePotentialClifford269.complexPot ![0, 0, 0] 1 0 0 0
/-- coefficient `h * p` -/
noncomputable def V4 : CValue → CValue :=
  Input2ChargeOnePotentialClifford269.complexPot ![0, 0, 0] 0 1 1 0
/-- coefficient `h * q` -/
noncomputable def V5 : CValue → CValue :=
  Input2ChargeOnePotentialClifford269.complexPot ![0, 0, 0] 0 1 0 1

/-- Five-coefficient split of the literal complexified potential. -/
theorem complexPot_split (n : Fin 3 → ℝ) (g2 h p q : ℝ) (z : CValue) :
    Input2ChargeOnePotentialClifford269.complexPot n g2 h p q z =
      ((n 0 : ℝ) : ℂ) • V1 z + ((n 1 : ℝ) : ℂ) • V2 z + ((g2 : ℝ) : ℂ) • V3 z +
        ((h * p : ℝ) : ℂ) • V4 z + ((h * q : ℝ) : ℂ) • V5 z := by
  simp only [V1, V2, V3, V4, V5, Input2ChargeOnePotentialClifford269.complexPot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [reconstructedPotential_split (n 0) (n 1) g2 h p q,
    reconstructedPotential_split (n 0) (n 1) g2 h p q]
  apply PiLp.ext
  intro rk
  apply Complex.ext <;>
    simp [KWPairPrincipal314.complexify, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The literal `complexPot` at fixed coefficients, as a ℂ-linear map (1042's linearity). -/
noncomputable def complexPotLin (n : Fin 3 → ℝ) (g2 h p q : ℝ) : CValue →ₗ[ℂ] CValue where
  toFun := Input2ChargeOnePotentialClifford269.complexPot n g2 h p q
  map_add' := Input2AngularFullActionLinearity336.complexPot_add n g2 h p q
  map_smul' := Input2AngularFullActionLinearity336.complexPot_smul n g2 h p q

/-- At fixed coefficients, the literal `complexPot` is continuous (finite dimension). -/
theorem complexPot_continuous (n : Fin 3 → ℝ) (g2 h p q : ℝ) :
    Continuous (Input2ChargeOnePotentialClifford269.complexPot n g2 h p q) :=
  (complexPotLin n g2 h p q).continuous_of_finiteDimensional

/-- Coordinates of the base point are continuous. -/
theorem coord_continuous (j : Fin 3) : Continuous fun x : Euc3 × CValue => x.1 j :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst

/-- Reduction: the zero-order term is continuous on any set where the inverse height is.
The inverse height is the only coefficient that is not continuous everywhere. -/
theorem complexPot_continuousOn_of_inv (s : Set (Euc3 × CValue))
    (hinv : ContinuousOn (fun x : Euc3 × CValue => (x.1 2)⁻¹) s) :
    ContinuousOn (fun x : Euc3 × CValue =>
      Input2ChargeOnePotentialClifford269.complexPot (fun j => x.1 j)
        ((x.1 2)⁻¹ + x.1 2) ((x.1 2)⁻¹) (x.1 0) (x.1 1) x.2) s := by
  have hof : ∀ {f : Euc3 × CValue → ℝ}, ContinuousOn f s →
      ContinuousOn (fun x => (f x : ℂ)) s :=
    fun hf => Complex.continuous_ofReal.comp_continuousOn hf
  have hV1 : Continuous V1 := complexPot_continuous ![1, 0, 0] 0 0 0 0
  have hV2 : Continuous V2 := complexPot_continuous ![0, 1, 0] 0 0 0 0
  have hV3 : Continuous V3 := complexPot_continuous ![0, 0, 0] 1 0 0 0
  have hV4 : Continuous V4 := complexPot_continuous ![0, 0, 0] 0 1 1 0
  have hV5 : Continuous V5 := complexPot_continuous ![0, 0, 0] 0 1 0 1
  have h0 : ContinuousOn (fun x : Euc3 × CValue => x.1 0) s := (coord_continuous 0).continuousOn
  have h1 : ContinuousOn (fun x : Euc3 × CValue => x.1 1) s := (coord_continuous 1).continuousOn
  have h2 : ContinuousOn (fun x : Euc3 × CValue => x.1 2) s := (coord_continuous 2).continuousOn
  have t1 := (hof h0).smul (hV1.comp continuous_snd).continuousOn
  have t2 := (hof h1).smul (hV2.comp continuous_snd).continuousOn
  have t3 := (hof (hinv.add h2)).smul (hV3.comp continuous_snd).continuousOn
  have t4 := (hof (hinv.mul h0)).smul (hV4.comp continuous_snd).continuousOn
  have t5 := (hof (hinv.mul h1)).smul (hV5.comp continuous_snd).continuousOn
  refine ContinuousOn.congr ((((t1.add t2).add t3).add t4).add t5) ?_
  intro x _
  exact complexPot_split (fun j => x.1 j) ((x.1 2)⁻¹ + x.1 2) ((x.1 2)⁻¹) (x.1 0) (x.1 1) x.2

theorem complexPot_continuousOn :
    ContinuousOn (fun x : Euc3 × CValue =>
      Input2ChargeOnePotentialClifford269.complexPot (fun j => x.1 j)
        ((x.1 2)⁻¹ + x.1 2) ((x.1 2)⁻¹) (x.1 0) (x.1 1) x.2)
      {x : Euc3 × CValue | x.1 2 ≠ 0} := by
  exact complexPot_continuousOn_of_inv _
    ((coord_continuous 2).continuousOn.inv₀ (fun x hx => hx))

end Input2PotContinuity581
