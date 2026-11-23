import CapBasisFirst341

set_option autoImplicit false
noncomputable section
open Set KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWAlignedAugmentedSource KWA3StaticSlices KWA3OutputL2 KWA3TransverseSymmetry

namespace KWCapBasis341

theorem bracket_add_left (a b c : Vec) :
    bracket (a + b) c = bracket a c + bracket b c := by
  funext k
  fin_cases k <;> simp [bracket, Pi.add_apply] <;> ring

theorem bracket_add_right (a b c : Vec) :
    bracket a (b + c) = bracket a b + bracket a c := by
  funext k
  fin_cases k <;> simp [bracket, Pi.add_apply] <;> ring

theorem cov_zero_add (A a b : Fields) (i j : Fin 4) :
    cov A (a + b) 0 i j = cov A a 0 i j + cov A b 0 i j := by
  simp only [cov, Pi.zero_apply, zero_add, Pi.add_apply, bracket_add_right]

theorem linearC_zero_add (A P a b c e : Fields) (i j : Fin 4) :
    linearC A P (a + c) (b + e) 0 i j =
      linearC A P a b 0 i j + linearC A P c e 0 i j := by
  simp only [linearC, cov_zero_add, Pi.add_apply, bracket_add_left, bracket_add_right]
  abel

theorem linearB_zero_add (A P a b c e : Fields) (i j : Fin 4) :
    linearB A P (a + c) (b + e) 0 i j =
      linearB A P a b 0 i j + linearB A P c e 0 i j := by
  simp only [linearB, cov_zero_add, Pi.add_apply, bracket_add_left]
  abel

theorem hodge_add (B C : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (B + C) i j = hodge B i j + hodge C i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge, Pi.add_apply, neg_add] <;> abel

theorem linearQ_zero_add (A P a b c e : Fields) (i j : Fin 4) :
    linearQ A P (a + c) (b + e) 0 0 i j =
      linearQ A P a b 0 0 i j + linearQ A P c e 0 0 i j := by
  have hb : linearB A P (a + c) (b + e) 0 =
      linearB A P a b 0 + linearB A P c e 0 := by
    funext i j
    exact linearB_zero_add A P a b c e i j
  simp only [linearQ, linearC_zero_add, hb, hodge_add]
  abel

theorem linearG_zero_add (A P a b c e : Fields) :
    linearG A P (a + c) (b + e) 0 =
      linearG A P a b 0 + linearG A P c e 0 := by
  simp only [linearG, cov_zero_add, Pi.add_apply, bracket_add_left]
  abel

theorem gaugeS_zero_add (A P a b c e : Fields) :
    gaugeS A P (a + c) (b + e) 0 =
      gaugeS A P a b 0 + gaugeS A P c e 0 := by
  simp only [gaugeS, cov_zero_add, Pi.add_apply, bracket_add_right]
  abel

theorem potential_add (d : KWTargetApproximation.Data) (x : SpatialPoint)
    (u v : Value) : potential d x (u + v) = potential d x u + potential d x v := by
  have hc : connectionValue (u + v) = connectionValue u + connectionValue v := rfl
  have hp : higgsValue (u + v) = higgsValue u + higgsValue v := rfl
  have hr (A P : Fields) :
      orderedRows A P (connectionValue (u + v)) (higgsValue (u + v)) 0 0 =
        orderedRows A P (connectionValue u) (higgsValue u) 0 0 +
        orderedRows A P (connectionValue v) (higgsValue v) 0 0 := by
    rw [hc, hp]
    funext r
    fin_cases r <;> simp [orderedRows, Pi.add_apply,
      linearQ_zero_add, linearG_zero_add, gaugeS_zero_add]
  simp only [potential, hr, normalize_add]

noncomputable def potentialLinear (d : KWTargetApproximation.Data) (x : SpatialPoint) :
    Value →ₗ[ℝ] Value where
  toFun := potential d x
  map_add' := potential_add d x
  map_smul' c u := KWCapBound333.fibre_smul _ _ c u

theorem basisInput_apply (r c : Fin 8) (k l : Fin 3) :
    basisInput r k c l = if c = r then (if l = k then 1 else 0) else 0 := by
  by_cases h : c = r
  · subst c
    simp [basisInput, Pi.single_apply]
  · simp [basisInput, Pi.single_apply, h]

theorem basis_decomposition (u : Value) :
    u = ∑ r : Fin 8, ∑ k : Fin 3, u r k • basisInput r k := by
  funext r k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisInput_apply,
    mul_ite, mul_one, mul_zero]
  simp

theorem potential_basis_decomposition (d : KWTargetApproximation.Data)
    (x : SpatialPoint) (u : Value) :
    potential d x u = ∑ r : Fin 8, ∑ k : Fin 3,
      u r k • potential d x (basisInput r k) := by
  simpa only [map_sum, map_smul] using
    congrArg (potentialLinear d x) (basis_decomposition u)

theorem pack_le_five_raw (u : Value) : ‖pack u‖ ≤ 5 * ‖u‖ := by
  calc
    ‖pack u‖ = ‖packMap u‖ := rfl
    _ ≤ ‖packMap‖ * ‖u‖ := packMap.le_opNorm u
    _ ≤ 5 * ‖u‖ := mul_le_mul_of_nonneg_right packMap_bound (norm_nonneg _)

/-- Finite coordinate bounds for one fixed input, before basis assembly. -/
theorem fixed_input_bound (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (K : Set SpatialPoint)
    (hK : IsCompact K) (hH : K ⊆ KWA3SliceCore.spatialH) (u : Value) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖pack (potential d x u)‖ ≤ C := by
  choose M hM0 hM using fun r k => coefficient_bound d hs K hK hH u r k
  let C : ℝ := ∑ r : Fin 8, ∑ k : Fin 3, M r k
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun k _ => hM0 r k
  have hMC (r : Fin 8) (k : Fin 3) : M r k ≤ C := by
    exact (Finset.single_le_sum (fun j _ => hM0 r j) (Finset.mem_univ k)).trans
      (Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j _ => hM0 i j) (Finset.mem_univ r))
  refine ⟨5 * C, mul_nonneg (by norm_num) hC0, ?_⟩
  intro x hx
  have hv : ‖potential d x u‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg hC0).mpr
    intro r
    apply (pi_norm_le_iff_of_nonneg hC0).mpr
    intro k
    exact (hM r k x hx).trans (hMC r k)
  exact (pack_le_five_raw _).trans (mul_le_mul_of_nonneg_left hv (by norm_num))

/-- The generic finite norm calculation keeps the actual background opaque. -/
theorem bound_of_basis_bounds (L : Value →ₗ[ℝ] OutputValue)
    (C : Fin 8 → Fin 3 → ℝ) (hC0 : ∀ r k, 0 ≤ C r k)
    (hC : ∀ r k, ‖L (basisInput r k)‖ ≤ C r k) (u : Value) :
    ‖L u‖ ≤ (∑ r : Fin 8, ∑ k : Fin 3, C r k) * ‖pack u‖ := by
  have he : L u = ∑ r : Fin 8, ∑ k : Fin 3, u r k • L (basisInput r k) := by
    simpa only [map_sum, map_smul] using congrArg L (basis_decomposition u)
  calc
    ‖L u‖ = ‖∑ r : Fin 8, ∑ k : Fin 3, u r k • L (basisInput r k)‖ := congrArg norm he
    _ ≤ ∑ r : Fin 8, ∑ k : Fin 3,
        ‖u r k • L (basisInput r k)‖ := by
      exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun r _ => norm_sum_le _ _)
    _ ≤ ∑ r : Fin 8, ∑ k : Fin 3, C r k * ‖pack u‖ := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro k _
      rw [norm_smul, Real.norm_eq_abs]
      have hi : |u r k| ≤ ‖pack u‖ := PiLp.norm_apply_le (pack u) (r,k)
      calc
        |u r k| * ‖L (basisInput r k)‖ ≤
          ‖pack u‖ * C r k := mul_le_mul hi (hC r k) (norm_nonneg _) (norm_nonneg _)
        _ = C r k * ‖pack u‖ := mul_comm _ _
    _ = (∑ r : Fin 8, ∑ k : Fin 3, C r k) * ‖pack u‖ := by
      simp only [Finset.sum_mul]

/-- Uniform actual-potential bound; all 24 inputs enter through their fixed basis columns. -/
theorem compact_potential_bound (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (K : Set SpatialPoint)
    (hK : IsCompact K) (hH : K ⊆ KWA3SliceCore.spatialH) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ u : Value,
      ‖pack (potential d x u)‖ ≤ B * ‖pack u‖ := by
  choose C hC0 hC using fun r k => fixed_input_bound d hs K hK hH (basisInput r k)
  refine ⟨∑ r : Fin 8, ∑ k : Fin 3, C r k,
    Finset.sum_nonneg (fun r _ => Finset.sum_nonneg fun k _ => hC0 r k), ?_⟩
  intro x hx u
  exact bound_of_basis_bounds (packMap.toLinearMap.comp (potentialLinear d x)) C hC0
    (fun r k => hC r k x hx) u

end KWCapBasis341
