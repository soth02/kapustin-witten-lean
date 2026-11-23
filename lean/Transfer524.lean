import Barrier524
set_option autoImplicit false
open Filter Topology
namespace KWGT231BarB

noncomputable def axis (t : ℝ) : Fin 3 → ℝ := Function.update (fun _ => 0) 2 t
noncomputable def reflect (x : Fin 3 → ℝ) : Fin 3 → ℝ := Function.update x 2 (-x 2)
noncomputable def slicePoint (p : Fin 4 → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cases (p 0) (fun k => p k.succ + x ((Equiv.swap j 2) k))
noncomputable def phi (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (j : Fin 3)
    (x : Fin 3 → ℝ) : ℝ :=
  (h (slicePoint p j x) - h (slicePoint p j (reflect x))) / 2

theorem phi_axis_zero (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (j : Fin 3) :
    phi h p j (axis 0) = 0 := by
  have he : reflect (axis 0) = axis 0 := by
    ext i; fin_cases i <;> simp [reflect, axis]
  simp only [phi, he, sub_self, zero_div]

theorem axis_mem (R t : ℝ) (ht : 0 < t) (htR : t < R) : axis t ∈ HalfBall R := by
  change (0 : ℝ)^2 + 0^2 + t^2 < R^2 ∧ 0 < t
  constructor
  · nlinarith
  · exact ht

theorem psi_axis_le (R M0 M2 t : ℝ) (hR : R ≠ 0) (h0 : 0 ≤ M0) (h2 : 0 ≤ M2) :
    psi R M0 M2 (axis t) ≤ (3 / R * M0 + R / 2 * M2) * t := by
  have he : psi R M0 M2 (axis t) =
      (3 / R * M0 + R / 2 * M2) * t - (2 * (M0/R^2) + M2/2) * t^2 := by
    simp [psi, axis]
    field_simp
    <;> ring
  rw [he]
  have hn : 0 ≤ (2 * (M0/R^2) + M2/2) * t^2 := by positivity
  linarith

/-- Explicit residual on the fixed translated/permuted reflected slice.
It does not assert GT231 or an interior gradient inequality. The comparison-field
regularity, Laplacian inequalities, boundary signs, and derivative identification
remain proof obligations. -/
noncomputable def SliceComparisonTransfer : Prop :=
  ∀ (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (R M0 M2 : ℝ), 0 < R →
    ContDiffOn ℝ 2 h {q | KWHGradGT313.sdist2 p q < (3 * R / 2)^2} →
    (∀ q, KWHGradGT313.sdist2 p q ≤ R^2 → |h q| ≤ M0) →
    (∀ q, KWHGradGT313.sdist2 p q ≤ R^2 → |KWHGradGT313.lap h q| ≤ M2) →
    ∀ j : Fin 3,
      HasDerivAt (fun t => phi h p j (axis t)) (KWStaticKWReconstruction.gradient h j p) 0 ∧
      ∀ e : ℝ, e = 1 ∨ e = -1 →
        ContinuousOn (fun x => psi R M0 M2 x + e * phi h p j x) (closure (HalfBall R)) ∧
        ContDiffOn ℝ 2 (fun x => psi R M0 M2 x + e * phi h p j x) (HalfBall R) ∧
        (∀ x ∈ HalfBall R, claplace (fun y => psi R M0 M2 y + e * phi h p j y) x ≤ 0) ∧
        (∀ x ∈ frontier (HalfBall R), 0 ≤ psi R M0 M2 x + e * phi h p j x)

theorem abs_le_of_minPrinciple (hMP : HalfBallMinPrinciple) (R M0 M2 : ℝ)
    (f : (Fin 3 → ℝ) → ℝ) (hR : 0 < R)
    (hs : ∀ e : ℝ, e = 1 ∨ e = -1 →
      ContinuousOn (fun x => psi R M0 M2 x + e * f x) (closure (HalfBall R)) ∧
      ContDiffOn ℝ 2 (fun x => psi R M0 M2 x + e * f x) (HalfBall R) ∧
      (∀ x ∈ HalfBall R, claplace (fun y => psi R M0 M2 y + e * f y) x ≤ 0) ∧
      (∀ x ∈ frontier (HalfBall R), 0 ≤ psi R M0 M2 x + e * f x)) :
    ∀ x ∈ HalfBall R, |f x| ≤ psi R M0 M2 x := by
  intro x hx
  obtain ⟨hc1, hd1, hl1, hb1⟩ := hs 1 (Or.inl rfl)
  obtain ⟨hcn, hdn, hln, hbn⟩ := hs (-1) (Or.inr rfl)
  have hp := hMP R _ hR hc1 hd1 hl1 hb1 x hx
  have hn := hMP R _ hR hcn hdn hln hbn x hx
  apply abs_le.mpr
  constructor <;> nlinarith

theorem derivative_bound (R M0 M2 g : ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (hR : 0 < R) (h0 : 0 ≤ M0) (h2 : 0 ≤ M2) (hf0 : f (axis 0) = 0)
    (hd : HasDerivAt (fun t => f (axis t)) g 0)
    (hb : ∀ x ∈ HalfBall R, |f x| ≤ psi R M0 M2 x) :
    |g| ≤ 3 / R * M0 + R / 2 * M2 := by
  have hl : Tendsto (fun t : ℝ => |f (axis t) / t|) (𝓝[>] 0) (𝓝 |g|) := by
    simpa only [zero_add, hf0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using hd.tendsto_slope_zero_right.abs
  apply le_of_tendsto hl
  have hsmall : Set.Iio R ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hR)
  filter_upwards [hsmall, self_mem_nhdsWithin] with t htR ht
  have htp : 0 < t := ht
  have htr : t < R := htR
  rw [abs_div, abs_of_pos htp, div_le_iff₀ htp]
  exact (hb (axis t) (axis_mem R t htp htr)).trans (psi_axis_le R M0 M2 t hR.ne' h0 h2)

theorem gt231_of_minPrinciple_transfer (hMP : HalfBallMinPrinciple)
    (hTransfer : SliceComparisonTransfer) : KWHGradGT313.GT231 := by
  intro h p R M0 M2 hR hreg hamp hlap j
  have hp : KWHGradGT313.sdist2 p p ≤ R^2 := by
    simp [KWHGradGT313.sdist2, sq_nonneg]
  have h0 : 0 ≤ M0 := (abs_nonneg (h p)).trans (hamp p hp)
  have h2 : 0 ≤ M2 := (abs_nonneg (KWHGradGT313.lap h p)).trans (hlap p hp)
  obtain ⟨hd, hs⟩ := hTransfer h p R M0 M2 hR hreg hamp hlap j
  exact derivative_bound R M0 M2 _ (phi h p j) hR h0 h2 (phi_axis_zero h p j) hd
    (abs_le_of_minPrinciple hMP R M0 M2 (phi h p j) hR hs)

end KWGT231BarB
