import WDZ269

/-!
# Job 307 (ENERGY-STEPC3-WDNORM-Lean, attempt 3): `MultBound` for the gauged multiplier `Mθ`

* `Mth d θ g z` = the 286 multiplier `Mlin (A_d z + g z ⊗ e₀) (rotT (θ z) ∘ Φ_d z) (frozenA z) (frozenPhi z)`
  (286 REVIEW:22; `g` is the gradient slot, `g = ∂θ` in the 286 reading, left generic here);
* `entry_gen` / `entry_rot`: the 274 bad entry of `Mth` is `e^{-U}(cos θ Pr + sin θ Pi) - 1/y`, and at
  `θ = arg P` it is `(e^{-h₀} - 1)/y` (`h₀ = U - log (y|P|)`);
* `sq_sum_le_of_entries`: operator bound from the 24 × 24 entries (Cauchy–Schwarz, constant 24);
* `multBound_of_HEnt`: `MultBound D dD (24 κ) (Mth d θ g)` from the named entry bound `HEnt … κ`;
* `AOTyped_of_theta`: the 245 binder `AOTyped d` through the accepted `AOTyped_of_Z` (Join265.lean:58).
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWMTheta307

open KWA3StaticSlices KWStaticKWAlgebra KWOperatorConjugation

/-- `e₀`, the rotation axis of `rotT`. -/
def e0 : Fin 3 → ℝ := ![1, 0, 0]

/-- The gauged multiplier (286 T1), gradient slot `g` generic. -/
def Mth (d : KWTargetApproximation.Data) (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ)
    (z : SpatialPoint) : (Fields × Fields) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ) :=
  KWWDZ269.Mlin (fun l => (staticSliceBackground d).1 z l + g z l • e0)
    (fun l => KWLeafO112.rotT (θ z) ((staticSliceBackground d).2 z l))
    (KWLeafO112.frozenA z) (KWLeafO112.frozenPhi z)

/-- The 274 witness input: value slot `b 1 = e₂`, all else zero. -/
def xb : Fields := fun i => if i = 1 then ![0, 0, 1] else 0

/-! ## 1. The bad entry -/

theorem entry_gen (d : KWTargetApproximation.Data) (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ)
    (z : SpatialPoint) :
    Mth d θ g z (0, xb) 0 0 =
      Real.cos (θ z) * (Real.exp (-KWTargetApproximation.U d (insertTime 0 z)) *
          KWTargetApproximation.Pr d (insertTime 0 z)) +
        Real.sin (θ z) * (Real.exp (-KWTargetApproximation.U d (insertTime 0 z)) *
          KWTargetApproximation.Pi d (insertTime 0 z)) - 1 / z 2 := by
  show KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows _ _ (0 : Fields) xb 0 0 -
      KWPrincipalSymbol.orderedRows (KWLeafO112.frozenA z) (KWLeafO112.frozenPhi z) (0 : Fields) xb 0 0) 0 0 = _
  rw [KWEnergyStepC3WDNorm265.normalize_rows]
  simp [KWPrincipalSymbol.orderedRows, gaugeS, cov, bracket, KWLeafO112.frozenPhi, KWLeafO112.frozenA,
    staticSliceBackground, restrictCorrection, KWTargetApproximation.staticBackground,
    KWStaticKWReconstruction.higgs, KWStaticKWDerivatives.reconstructedPhi, staticPhi, xb, Fin.sum_univ_four,
    KWLeafO112.rotT, e0]

/-- At `θ = arg P` (`cos θ·|P| = Pr`, `sin θ·|P| = Pi`) and `U = h₀ + log (y|P|)`: `(e^{-h₀} - 1)/y`. -/
theorem entry_rot (d : KWTargetApproximation.Data) (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ)
    (z : SpatialPoint) (m h0 : ℝ) (hm : 0 < m) (hy : 0 < z 2)
    (hc : Real.cos (θ z) * m = KWTargetApproximation.Pr d (insertTime 0 z))
    (hs : Real.sin (θ z) * m = KWTargetApproximation.Pi d (insertTime 0 z))
    (hU : KWTargetApproximation.U d (insertTime 0 z) = h0 + Real.log (z 2 * m)) :
    Mth d θ g z (0, xb) 0 0 = (Real.exp (-h0) - 1) / z 2 := by
  rw [entry_gen, ← hc, ← hs, hU, neg_add, Real.exp_add, Real.exp_neg (Real.log _),
    Real.exp_log (mul_pos hy hm)]
  have h1 := Real.sin_sq_add_cos_sq (θ z)
  field_simp
  linear_combination (Real.exp (-h0) * m * z 2 ^ 2) * h1

/-- Decomposition-table row for the bad entry: `|e^{-h₀} - 1| ≤ κ` gives the `κ/y` entry bound. -/
theorem entry_rot_bound (d : KWTargetApproximation.Data) (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ)
    (z : SpatialPoint) (m h0 κ : ℝ) (hm : 0 < m) (hy : 0 < z 2)
    (hc : Real.cos (θ z) * m = KWTargetApproximation.Pr d (insertTime 0 z))
    (hs : Real.sin (θ z) * m = KWTargetApproximation.Pi d (insertTime 0 z))
    (hU : KWTargetApproximation.U d (insertTime 0 z) = h0 + Real.log (z 2 * m))
    (hk : |Real.exp (-h0) - 1| ≤ κ) :
    |Mth d θ g z (0, xb) 0 0| ≤ κ / z 2 := by
  rw [entry_rot d θ g z m h0 hm hy hc hs hU, abs_div, abs_of_pos hy]
  exact div_le_div_of_nonneg_right hk hy.le

/-! ## 2. Operator bound from entries -/

/-- Coordinate basis of `ℝ^24 = Fields × Fields`. -/
def E (p : Fin 2 × Fin 4 × Fin 3) : Fields × Fields :=
  if p.1 = 0 then (Pi.single p.2.1 (Pi.single p.2.2 1), 0) else (0, Pi.single p.2.1 (Pi.single p.2.2 1))

/-- Coordinates. -/
def xc (x : Fields × Fields) (p : Fin 2 × Fin 4 × Fin 3) : ℝ :=
  if p.1 = 0 then x.1 p.2.1 p.2.2 else x.2 p.2.1 p.2.2

theorem decomp (x : Fields × Fields) : x = ∑ p, xc x p • E p := by
  refine Prod.ext ?_ ?_ <;> funext i k <;>
    fin_cases i <;> fin_cases k <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.sum_univ_three, E, xc,
      Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem xc_sq (x : Fields × Fields) :
    ∑ p, xc x p ^ 2 = ∑ i : Fin 4, ∑ k : Fin 3, ((x.1 i k) ^ 2 + (x.2 i k) ^ 2) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, xc, Finset.sum_add_distrib]

theorem sq_sum_le_of_entries (M : (Fields × Fields) →ₗ[ℝ] (Fin 8 → Fin 3 → ℝ)) (B : ℝ)
    (hB : ∀ p r k, (M (E p) r k) ^ 2 ≤ B) (x : Fields × Fields) :
    ∑ r : Fin 8, ∑ k : Fin 3, (M x r k) ^ 2 ≤
      576 * B * ∑ i : Fin 4, ∑ k : Fin 3, ((x.1 i k) ^ 2 + (x.2 i k) ^ 2) := by
  set N := ∑ i : Fin 4, ∑ k : Fin 3, ((x.1 i k) ^ 2 + (x.2 i k) ^ 2) with hNdef
  have hrep : ∀ r k, M x r k = ∑ p, xc x p * M (E p) r k := by
    intro r k
    conv_lhs => rw [decomp x]
    simp [map_sum, map_smul, Finset.sum_apply]
  have hrow : ∀ r k, (M x r k) ^ 2 ≤ N * (24 * B) := by
    intro r k
    have hcol : ∑ p, (M (E p) r k) ^ 2 ≤ 24 * B := by
      calc ∑ p, (M (E p) r k) ^ 2 ≤ ∑ _p : Fin 2 × Fin 4 × Fin 3, B :=
            Finset.sum_le_sum (fun p _ => hB p r k)
        _ = 24 * B := by simp
    have hN0 : 0 ≤ N := by rw [hNdef]; positivity
    rw [hrep]
    calc (∑ p, xc x p * M (E p) r k) ^ 2 ≤ (∑ p, xc x p ^ 2) * ∑ p, (M (E p) r k) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ N * (24 * B) := by rw [xc_sq, ← hNdef]; exact mul_le_mul_of_nonneg_left hcol hN0
  calc ∑ r : Fin 8, ∑ k : Fin 3, (M x r k) ^ 2 ≤ ∑ _r : Fin 8, ∑ _k : Fin 3, N * (24 * B) :=
        Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun k _ => hrow r k))
    _ = 576 * B * N := by simp; ring

/-! ## 3. `MultBound` for `Mth` from the named entry bound -/

/-- Named entry bound (the 081 A_O / S3 content, as a hypothesis): every entry of `Mth` is `≤ κ/y` on the strip. -/
def HEnt (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (g : SpatialPoint → Fin 4 → ℝ) (κ : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ p r k, |Mth d θ g z (E p) r k| ≤ κ / z 2

theorem multBound_of_HEnt (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (κ : ℝ) (h : HEnt d D dD θ g κ) :
    KWEnergyStepC3WDNorm265.MultBound D dD (24 * κ) (Mth d θ g) := by
  intro z hz x
  have hB : ∀ p r k, (Mth d θ g z (E p) r k) ^ 2 ≤ (κ / z 2) ^ 2 := by
    intro p r k
    obtain ⟨h1, h2⟩ := abs_le.mp (h z hz p r k)
    exact sq_le_sq' h1 h2
  refine (sq_sum_le_of_entries (Mth d θ g z) _ hB x).trans (le_of_eq ?_)
  ring

/-- Necessity (threshold side): `MultBound … c (Mth …)` at a strip point with the `arg P` data forces
`(e^{-h₀} - 1)² ≤ c²`. -/
theorem mult_necessary (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD c : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ)
    (hB : KWEnergyStepC3WDNorm265.MultBound D dD c (Mth d θ g))
    (z : SpatialPoint) (hz : z ∈ KWEnergyStepC3S11Lean245.strip D dD) (m h0 : ℝ) (hm : 0 < m) (hy : 0 < z 2)
    (hc : Real.cos (θ z) * m = KWTargetApproximation.Pr d (insertTime 0 z))
    (hs : Real.sin (θ z) * m = KWTargetApproximation.Pi d (insertTime 0 z))
    (hU : KWTargetApproximation.U d (insertTime 0 z) = h0 + Real.log (z 2 * m)) :
    (Real.exp (-h0) - 1) ^ 2 ≤ c ^ 2 := by
  have h := hB z hz (0, xb)
  have hx : ∑ i : Fin 4, ∑ k : Fin 3, (((0 : Fields × Fields).1 i k) ^ 2 + (xb i k) ^ 2) = 1 := by
    simp [xb, Fin.sum_univ_four, Fin.sum_univ_three]
  have hx' : c ^ 2 * ((∑ i : Fin 4, ∑ k : Fin 3, (((0 : Fields × Fields).1 i k) ^ 2 + (xb i k) ^ 2)) / z 2 ^ 2) =
      c ^ 2 * (1 / z 2 ^ 2) := by rw [hx]
  have h2 := le_trans h (le_of_eq hx')
  have hsingle : (Mth d θ g z (0, xb) 0 0) ^ 2 ≤ ∑ r : Fin 8, ∑ k : Fin 3, (Mth d θ g z (0, xb) r k) ^ 2 := by
    calc (Mth d θ g z (0, xb) 0 0) ^ 2 ≤ ∑ k : Fin 3, (Mth d θ g z (0, xb) 0 k) ^ 2 :=
          Finset.single_le_sum (f := fun k => (Mth d θ g z (0, xb) 0 k) ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ 0)
      _ ≤ _ := Finset.single_le_sum (f := fun r => ∑ k : Fin 3, (Mth d θ g z (0, xb) r k) ^ 2)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ 0)
  rw [entry_rot d θ g z m h0 hm hy hc hs hU] at hsingle
  have hy2 : 0 < z 2 ^ 2 := by positivity
  have hy0 : z 2 ≠ 0 := hy.ne'
  have := hsingle.trans h2
  rw [div_pow, div_le_iff₀ hy2] at this
  have e : c ^ 2 * (1 / z 2 ^ 2) * z 2 ^ 2 = c ^ 2 := by field_simp
  linarith [e]

/-! ## 4. Consumer: `AOTyped d` through the accepted `AOTyped_of_Z` -/

/-- Split binder at the gauged multiplier: per D1 disk, `HTheta`, `ZeroN` for `Mth d θ g`, and the named entry bound
with `2√5·24κ ≤ 1`. Binder guard: none (the 245 consumer adds `ValidData d`, `ScalarData d`). -/
def AOSplitTheta (d : KWTargetApproximation.Data) : Prop :=
  ∀ D : Set (ℝ × ℝ), KWEnergyStepC3S11Lean245.diskD1 d D →
    ∃ (dD : ℝ) (θ : SpatialPoint → ℝ) (L : ℝ) (g : SpatialPoint → Fin 4 → ℝ) (κ : ℝ),
      KWEnergyStepC3AOTyped253.HTheta D dD θ L ∧ 0 ≤ κ ∧ 2 * Real.sqrt 5 * (24 * κ) ≤ 1 ∧
        KWEnergyStepC3WDNorm265.ZeroN d D dD θ (Mth d θ g) ∧ HEnt d D dD θ g κ

theorem AOSplitZ_of_theta (d : KWTargetApproximation.Data) (h : AOSplitTheta d) :
    KWEnergyStepC3WDNorm265.AOSplitZ d := by
  intro D hD
  obtain ⟨dD, θ, L, g, κ, hθ, hκ, hc, hZ, hE⟩ := h D hD
  exact ⟨dD, θ, L, 24 * κ, Mth d θ g, hθ, by positivity, hc, hZ, multBound_of_HEnt d D dD θ g κ hE⟩

/-- **Exported**: `AOTyped d` (245 binder) from `HTheta`, `ZeroN (Mth)` and the entry bound. -/
theorem AOTyped_of_theta (d : KWTargetApproximation.Data) (h : AOSplitTheta d) :
    KWEnergyStepC3S11Lean245.AOTyped d :=
  KWEnergyStepC3WDNorm265.AOTyped_of_Z d (AOSplitZ_of_theta d h)

end KWMTheta307
