import Input2OrdinaryPhaseRegularity142
set_option autoImplicit false
open Set
namespace Input2RootpointOrdinaryCollar196
theorem compact_rootpoint_ordinary_collar
    (d : KWTargetApproximation.Data)
    (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
    (hhalf : K ⊆ {x : Fin 3 → ℝ | 0 ≤ x 2})
    (hroots : Disjoint K
      ({![d.a, 0, 0], ![-d.a, 0, 0]} : Set (Fin 3 → ℝ))) :
    ∃ h : ℝ, 0 < h ∧ ∀ x ∈ K, x 2 ≤ h →
      0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1] := by
  let B : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  have hBx : ∀ x : Fin 3 → ℝ,
      B x = Real.sqrt ((x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2) :=
    fun x => Input2OrdinaryPhaseRegularity142.B_spatial d x
  have hB_eq : B = fun x : Fin 3 → ℝ =>
      Real.sqrt ((x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2) :=
    funext hBx
  have hpr : Continuous (fun x : Fin 3 → ℝ => x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) :=
    (((continuous_apply (0 : Fin 3)).pow 2).sub
      ((continuous_apply (1 : Fin 3)).pow 2)).sub continuous_const
  have hpi : Continuous (fun x : Fin 3 → ℝ => 2 * x 0 * x 1) :=
    (continuous_const.mul (continuous_apply (0 : Fin 3))).mul
      (continuous_apply (1 : Fin 3))
  have hBcont : Continuous B := by
    rw [hB_eq]
    exact ((hpr.pow 2).add (hpi.pow 2)).sqrt
  have hfac : ∀ x : Fin 3 → ℝ,
      (x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2 =
        ((x 0 - d.a) ^ 2 + x 1 ^ 2) * ((x 0 + d.a) ^ 2 + x 1 ^ 2) := by
    intro x
    ring
  have hzero_floor : ∀ x : Fin 3 → ℝ, B x ≤ 0 → x 2 = 0 →
      x ∈ ({![d.a, 0, 0], ![-d.a, 0, 0]} : Set (Fin 3 → ℝ)) := by
    intro x hxB hx2
    have hrad_le : ((x 0 - d.a) ^ 2 + x 1 ^ 2) * ((x 0 + d.a) ^ 2 + x 1 ^ 2) ≤ 0 := by
      by_contra hrad_pos
      have hpos : 0 < (x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2 := by
        rw [hfac x]
        exact not_le.mp hrad_pos
      have hBpos : 0 < B x := by
        rw [hBx x]
        exact Real.sqrt_pos.mpr hpos
      linarith
    have hrad_nonneg : 0 ≤ ((x 0 - d.a) ^ 2 + x 1 ^ 2) * ((x 0 + d.a) ^ 2 + x 1 ^ 2) := by
      positivity
    have hrad_zero : ((x 0 - d.a) ^ 2 + x 1 ^ 2) * ((x 0 + d.a) ^ 2 + x 1 ^ 2) = 0 :=
      le_antisymm hrad_le hrad_nonneg
    rcases mul_eq_zero.mp hrad_zero with h1 | h2
    · have ha0 : (x 0 - d.a) ^ 2 = 0 := by linarith [sq_nonneg (x 0 - d.a), sq_nonneg (x 1)]
      have hb0 : x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 0 - d.a), sq_nonneg (x 1)]
      have hx0 : x 0 = d.a := by linarith [pow_eq_zero ha0]
      have hx1 : x 1 = 0 := pow_eq_zero hb0
      have hxeq : x = ![d.a, 0, 0] := by
        ext i
        fin_cases i <;> simp [hx0, hx1, hx2]
      simp [hxeq]
    · have ha0 : (x 0 + d.a) ^ 2 = 0 := by linarith [sq_nonneg (x 0 + d.a), sq_nonneg (x 1)]
      have hb0 : x 1 ^ 2 = 0 := by linarith [sq_nonneg (x 0 + d.a), sq_nonneg (x 1)]
      have hx0 : x 0 = -d.a := by linarith [pow_eq_zero ha0]
      have hx1 : x 1 = 0 := pow_eq_zero hb0
      have hxeq : x = ![-d.a, 0, 0] := by
        ext i
        fin_cases i <;> simp [hx0, hx1, hx2]
      simp [hxeq]
  let Z : Set (Fin 3 → ℝ) := K ∩ {x : Fin 3 → ℝ | B x ≤ 0}
  have hZ_comp : IsCompact Z := hK.inter_right (isClosed_le hBcont continuous_const)
  have hZ_pos : ∀ x ∈ Z, 0 < x 2 := by
    intro x hxZ
    have hxK : x ∈ K := hxZ.1
    have hxB : B x ≤ 0 := hxZ.2
    have hx_nonneg : 0 ≤ x 2 := hhalf hxK
    have hx2_ne : x 2 ≠ 0 := by
      intro hx2
      exact Set.disjoint_left.mp hroots hxK (hzero_floor x hxB hx2)
    exact lt_of_le_of_ne hx_nonneg (Ne.symm hx2_ne)
  rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
  · refine ⟨1, zero_lt_one, fun x hxK _ => ?_⟩
    by_contra hnot
    have hxZ : x ∈ Z := ⟨hxK, not_lt.mp hnot⟩
    rw [hZ_empty] at hxZ
    exact hxZ
  · obtain ⟨z, hzZ, hzmin⟩ :=
      hZ_comp.exists_isMinOn hZ_ne (continuous_apply (2 : Fin 3)).continuousOn
    have hm_pos : 0 < z 2 := hZ_pos z hzZ
    refine ⟨z 2 / 2, half_pos hm_pos, fun x hxK hxh => ?_⟩
    by_contra hnot
    have hxZ : x ∈ Z := ⟨hxK, not_lt.mp hnot⟩
    have hzx : z 2 ≤ x 2 := hzmin hxZ
    linarith
end Input2RootpointOrdinaryCollar196
