import Chart371

noncomputable section
set_option autoImplicit false
namespace KWXNorm371

/-- The rho=y sum norm, replacing the automatically inherited old quotient norm. -/
noncomputable instance instNormXprime371 : Norm Xprime := ⟨Nx⟩

theorem normCore371 : NormedSpace.Core ℝ Xprime where
  norm_nonneg := Nx_nonneg
  norm_smul c x := by simpa only [Real.norm_eq_abs] using Nx_smul c x
  norm_triangle := Nx_add_le
  norm_eq_zero_iff x := ⟨Nx_eq_zero x, fun h => h ▸ Nx_zero⟩

noncomputable instance instNormedAddCommGroupXprime371 : NormedAddCommGroup Xprime :=
  NormedAddCommGroup.ofCore normCore371

noncomputable instance instNormedSpaceXprime371 : NormedSpace ℝ Xprime :=
  NormedSpace.ofCore normCore371

theorem norm_formula (x : Xprime) :
    ‖x‖ = N (KWHmu396.Tq 0 0 x.val) +
      ∑ i : Fin 4, N (KWXprimeU1.RhoD (KWHmu396.Tq 0 0 x.val) i) := rfl

end KWXNorm371
