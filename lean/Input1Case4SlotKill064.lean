import RadialDefinitions718
import Input1DiskSquareTransfer1579
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1Case4SlotKill064

/-- Derivative part. If the coordinate `k` of a field differentiable at `q`
vanishes on a neighbourhood of `q`, every directional derivative of the field
at `q` has zero `k`-coordinate. Route: `proj k ∘L fderiv` and `0` are both
derivatives of `x ↦ psi x k` at `q`; uniqueness of the Frechet derivative. -/
theorem fderiv_coord_eq_zero (psi : Space → V) (q : Space)
    (hpsi : DifferentiableAt ℝ psi q) (k : Fin 8 × Fin 3)
    (hk : ∀ᶠ x in nhds q, psi x k = 0) (v : Space) :
    fderiv ℝ psi q v k = 0 := by
  have h1 : HasFDerivAt (fun x => psi x k)
      ((EuclideanSpace.proj k : V →L[ℝ] ℝ).comp (fderiv ℝ psi q)) q :=
    (EuclideanSpace.proj k : V →L[ℝ] ℝ).hasFDerivAt.comp q hpsi.hasFDerivAt
  have h2 : HasFDerivAt (fun x => psi x k) (0 : Space →L[ℝ] ℝ) q :=
    (hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq hk
  have h3 := congrArg (fun L : Space →L[ℝ] ℝ => L v) (h1.unique h2)
  simpa using h3

/-- Taubes' bracket with a zero second argument is zero. -/
theorem taubesBracket_zero_right (a : Space) : taubesBracket a 0 = 0 := by
  ext i
  fin_cases i <;> simp [taubesBracket]

/-- Connection part. `diagonalAd` acts row by row (KerRealSourceBindCore717
`diagonalAd`), so a zero row of `v` gives a zero row of `diagonalAd a v`. -/
theorem diagonalAd_row_eq_zero (a : Space) (v : V) (r : Fin 8)
    (hr : ∀ j : Fin 3, v (r, j) = 0) (j : Fin 3) :
    diagonalAd a v (r, j) = 0 := by
  have hrow : (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j' => v (r, j')) = 0 := by
    ext j'
    simp [hr]
  change taubesBracket a ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (fun j' => v (r, j'))) j = 0
  rw [hrow, taubesBracket_zero_right]
  rfl

/-- One slot: if row `r` of `psi` vanishes near `q`, the slot-`r` entries of
the literal Cartesian covariant derivative at `q` vanish. -/
theorem nablaCartesian_row_eq_zero (psi : Space → V) (q : Space)
    (hpsi : DifferentiableAt ℝ psi q) (r : Fin 8)
    (hr : ∀ᶠ x in nhds q, ∀ j : Fin 3, psi x (r, j) = 0) (i j : Fin 3) :
    nablaCartesian psi q i (r, j) = 0 := by
  unfold nablaCartesian
  rw [PiLp.add_apply,
    fderiv_coord_eq_zero psi q hpsi (r, j) (hr.mono fun x hx => hx j) (sigma i),
    diagonalAd_row_eq_zero (modelConnection q i) (psi q) r hr.self_of_nhds j, add_zero]

theorem slot_kill (psi : Space → V) (q : Space) (hpsi : DifferentiableAt ℝ psi q)
    (hslot : ∀ᶠ x in nhds q, ∀ j : Fin 3,
      psi x ((2 : Fin 8), j) = 0 ∧ psi x ((7 : Fin 8), j) = 0) :
    ∀ i j : Fin 3, nablaCartesian psi q i ((2 : Fin 8), j) = 0 ∧
      nablaCartesian psi q i ((7 : Fin 8), j) = 0 := by
  intro i j
  exact ⟨nablaCartesian_row_eq_zero psi q hpsi (2 : Fin 8)
      (hslot.mono fun x hx j' => (hx j').1) i j,
    nablaCartesian_row_eq_zero psi q hpsi (7 : Fin 8)
      (hslot.mono fun x hx j' => (hx j').2) i j⟩

theorem correction_zero (psi : Space → V) (q : Space) (hpsi : DifferentiableAt ℝ psi q)
    (hslot : ∀ᶠ x in nhds q, ∀ j : Fin 3,
      psi x ((2 : Fin 8), j) = 0 ∧ psi x ((7 : Fin 8), j) = 0) :
    (∑ j : Fin 3, (((modelHiggs q 0 j : ℝ) : ℂ) - Complex.I * ((modelHiggs q 1 j : ℝ) : ℂ)) *
      (((nablaCartesian psi q 0 ((7 : Fin 8), j) : ℝ) : ℂ) +
        ((nablaCartesian psi q 1 ((2 : Fin 8), j) : ℝ) : ℂ) +
        Complex.I * ((nablaCartesian psi q 0 ((2 : Fin 8), j) : ℝ) : ℂ) -
        Complex.I * ((nablaCartesian psi q 1 ((7 : Fin 8), j) : ℝ) : ℂ)) / 2) = 0 := by
  have h2 : ∀ i j : Fin 3, nablaCartesian psi q i ((2 : Fin 8), j) = 0 :=
    fun i j => (slot_kill psi q hpsi hslot i j).1
  have h7 : ∀ i j : Fin 3, nablaCartesian psi q i ((7 : Fin 8), j) = 0 :=
    fun i j => (slot_kill psi q hpsi hslot i j).2
  simp [h2, h7]

end Input1Case4SlotKill064
