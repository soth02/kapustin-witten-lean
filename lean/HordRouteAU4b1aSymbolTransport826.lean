import HordR444CoordinateOperator785
import ImpCutRegStatements773

set_option autoImplicit false
noncomputable section
namespace HordRouteAU4b1aSymbolTransport826
open HordR444CoordinateOperator785
open scoped ContDiff

abbrev E24 := EuclideanSpace ℝ (Fin 24)

/-- 785 `toCoord` followed by `(EuclideanSpace.equiv (Fin 24) ℝ).symm`, promoted to a continuous linear equivalence
    (finite dimension). The worker writes the body; no `Classical.choose` (R-CHOICE-115 reading, rule 20). -/
def e24 : State ≃L[ℝ] E24 :=
  (toCoord.trans (EuclideanSpace.equiv (Fin 24) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv

def A24 (j : Fin 4) : E24 →L[ℝ] E24 :=
  (e24 : State →L[ℝ] E24).comp ((M444 j).comp (e24.symm : E24 →L[ℝ] State))

def B1_24 : E24 →L[ℝ] E24 :=
  (e24 : State →L[ℝ] E24).comp (B1444.comp (e24.symm : E24 →L[ℝ] State))

/-- Zeroth-order coefficient with the 814 REVIEW F3 sign: `V24 z = +(z 3)⁻¹ • B1_24` (NOT the minus sign printed at
    814 CONTRACT.md:101 and :312). -/
def V24 (z : Fin 4 → ℝ) : E24 →L[ℝ] E24 := (z 3)⁻¹ • B1_24

theorem e24_coord (x : State) : (EuclideanSpace.equiv (Fin 24) ℝ) (e24 x) = toCoord x :=
  (EuclideanSpace.equiv (Fin 24) ℝ).apply_symm_apply (toCoord x)

theorem a24_conj (j : Fin 4) (x : State) : A24 j (e24 x) = e24 (M444 j x) := by
  simp [A24]

theorem b1_24_conj (x : State) : B1_24 (e24 x) = e24 (B1444 x) := by
  simp [B1_24]

open scoped Matrix in
theorem a24_coord (j : Fin 4) (u : E24) :
    (EuclideanSpace.equiv (Fin 24) ℝ) (A24 j u) =
      (MCoord785 j).map Int.cast *ᵥ (EuclideanSpace.equiv (Fin 24) ℝ) u := by
  have hu : u = e24 (ofCoord ((EuclideanSpace.equiv (Fin 24) ℝ) u)) := by
    apply (EuclideanSpace.equiv (Fin 24) ℝ).injective
    rw [e24_coord]
    exact (toCoord.apply_symm_apply _).symm
  conv_lhs => rw [hu, a24_conj, e24_coord, (coord444_matches j _).1]
  exact toCoord.apply_symm_apply _

open scoped Matrix in
theorem b1_24_coord (u : E24) :
    (EuclideanSpace.equiv (Fin 24) ℝ) (B1_24 u) =
      B1Coord785.map Int.cast *ᵥ (EuclideanSpace.equiv (Fin 24) ℝ) u := by
  have hu : u = e24 (ofCoord ((EuclideanSpace.equiv (Fin 24) ℝ) u)) := by
    apply (EuclideanSpace.equiv (Fin 24) ℝ).injective
    rw [e24_coord]
    exact (toCoord.apply_symm_apply _).symm
  conv_lhs => rw [hu, b1_24_conj, e24_coord, (coord444_matches 0 _).2]
  exact toCoord.apply_symm_apply _

theorem v24_contDiffOn : ContDiffOn ℝ (∞ : WithTop ℕ∞) V24 KWMW272.Slab := by
  have hcoord : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z : Fin 4 → ℝ => z 3) KWMW272.Slab :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
  have hinv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z : Fin 4 → ℝ => (z 3)⁻¹) KWMW272.Slab :=
    hcoord.inv (fun _ hz => ne_of_gt hz.1)
  exact hinv.smul contDiffOn_const

noncomputable def MReal (j : Fin 4) : Matrix (Fin 24) (Fin 24) ℝ :=
  (MCoord785 j).map Int.cast

noncomputable def symbolMatrix (ξ : Fin 4 → ℝ) : Matrix (Fin 24) (Fin 24) ℝ :=
  ∑ j : Fin 4, ξ j • MReal j

open scoped Matrix in
theorem clifford444_real (k l : Fin 4) :
    (MReal k)ᵀ * MReal l + (MReal l)ᵀ * MReal k =
      if k = l then (2 : Matrix (Fin 24) (Fin 24) ℝ) else 0 := by
  have h := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) (clifford444 k l)
  rw [map_add, map_mul, map_mul] at h
  change (MReal k)ᵀ * MReal l + (MReal l)ᵀ * MReal k =
    (Int.castRingHom ℝ).mapMatrix (if k = l then 2 else 0) at h
  rw [h]
  split_ifs
  · exact map_ofNat (RingHom.mapMatrix (Int.castRingHom ℝ)) 2
  · exact map_zero (RingHom.mapMatrix (Int.castRingHom ℝ))

open scoped Matrix in
theorem clifford444_real_smul (k l : Fin 4) :
    (MReal k)ᵀ * MReal l + (MReal l)ᵀ * MReal k =
      if k = l then (2 : ℝ) • (1 : Matrix (Fin 24) (Fin 24) ℝ) else 0 := by
  rw [clifford444_real, two_smul, one_add_one_eq_two]

open scoped Matrix in
theorem symbolMatrix_gram (ξ : Fin 4 → ℝ) :
    (symbolMatrix ξ)ᵀ * symbolMatrix ξ =
      (∑ j : Fin 4, ξ j ^ 2) • (1 : Matrix (Fin 24) (Fin 24) ℝ) := by
  have hG1 : (symbolMatrix ξ)ᵀ * symbolMatrix ξ =
      ∑ i : Fin 4, ∑ j : Fin 4, (ξ i * ξ j) • ((MReal i)ᵀ * MReal j) := by
    simp only [symbolMatrix, Matrix.transpose_sum, Matrix.transpose_smul]
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hG2 : (symbolMatrix ξ)ᵀ * symbolMatrix ξ =
      ∑ i : Fin 4, ∑ j : Fin 4, (ξ i * ξ j) • ((MReal j)ᵀ * MReal i) := by
    rw [hG1]
    rw [Finset.sum_comm (f := fun i j : Fin 4 => (ξ i * ξ j) • ((MReal i)ᵀ * MReal j))]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (ξ j) (ξ i)]
  have h2G : (2 : ℝ) • ((symbolMatrix ξ)ᵀ * symbolMatrix ξ) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (ξ i * ξ j) • ((MReal i)ᵀ * MReal j + (MReal j)ᵀ * MReal i) := by
    rw [two_smul]
    conv_lhs =>
      lhs
      rw [hG1]
    conv_lhs =>
      rhs
      rw [hG2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_add]
  have hinner (i : Fin 4) :
      (∑ j : Fin 4, (ξ i * ξ j) • ((MReal i)ᵀ * MReal j + (MReal j)ᵀ * MReal i)) =
        (2 : ℝ) • (ξ i ^ 2 • (1 : Matrix (Fin 24) (Fin 24) ℝ)) := by
    have hstep (j : Fin 4) :
        (ξ i * ξ j) • ((MReal i)ᵀ * MReal j + (MReal j)ᵀ * MReal i) =
          if i = j then (2 : ℝ) • (ξ i ^ 2 • (1 : Matrix (Fin 24) (Fin 24) ℝ)) else 0 := by
      rw [clifford444_real_smul]
      split_ifs with hij
      · subst hij
        rw [smul_smul, smul_smul, sq, mul_comm]
      · exact smul_zero _
    simp_rw [hstep, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp_rw [hinner, ← Finset.smul_sum, ← Finset.sum_smul] at h2G
  simpa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using congrArg ((2⁻¹ : ℝ) • ·) h2G

open scoped Matrix in
theorem symbol_coord (ξ : Fin 4 → ℝ) (v : E24) :
    (EuclideanSpace.equiv (Fin 24) ℝ) (∑ j : Fin 4, ξ j • A24 j v) =
      symbolMatrix ξ *ᵥ (EuclideanSpace.equiv (Fin 24) ℝ) v := by
  rw [map_sum (EuclideanSpace.equiv (Fin 24) ℝ)]
  simp_rw [map_smul, a24_coord]
  symm
  exact (map_sum (Matrix.mulVec.addMonoidHomLeft ((EuclideanSpace.equiv (Fin 24) ℝ) v))
    (fun j : Fin 4 => ξ j • MReal j) Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => Matrix.smul_mulVec_assoc (ξ j) (MReal j) _)

theorem sum_sq_pos_of_ne_zero {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    0 < ∑ j : Fin 4, ξ j ^ 2 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 4, ξ j₀ ≠ 0 := Function.ne_iff.mp hξ
  have hj₀_pos : 0 < ξ j₀ ^ 2 := by
    rw [sq]
    exact mul_self_pos.mpr hj₀
  exact lt_of_lt_of_le hj₀_pos
    (Finset.single_le_sum (fun j _ => sq_nonneg (ξ j)) (Finset.mem_univ j₀))

open scoped Matrix in
theorem a24_symbol_bijective : ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 →
    Function.Bijective (fun v : E24 => ∑ j : Fin 4, ξ j • A24 j v) := by
  intro ξ hξ
  have hnorm_pos : 0 < ∑ j : Fin 4, ξ j ^ 2 := sum_sq_pos_of_ne_zero hξ
  have hnorm_ne : (∑ j : Fin 4, ξ j ^ 2) ≠ 0 := ne_of_gt hnorm_pos
  have hinj : Function.Injective (fun v : E24 => ∑ j : Fin 4, ξ j • A24 j v) := by
    intro u v huv
    have hcoord := congrArg (EuclideanSpace.equiv (Fin 24) ℝ) huv
    rw [symbol_coord, symbol_coord] at hcoord
    have hgram : (symbolMatrix ξ)ᵀ *ᵥ (symbolMatrix ξ *ᵥ (EuclideanSpace.equiv (Fin 24) ℝ) u) =
        (symbolMatrix ξ)ᵀ *ᵥ (symbolMatrix ξ *ᵥ (EuclideanSpace.equiv (Fin 24) ℝ) v) :=
      congrArg ((symbolMatrix ξ)ᵀ *ᵥ ·) hcoord
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, symbolMatrix_gram,
      Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
      Matrix.one_mulVec, Matrix.one_mulVec] at hgram
    have heq : (EuclideanSpace.equiv (Fin 24) ℝ) u = (EuclideanSpace.equiv (Fin 24) ℝ) v := by
      simpa [inv_smul_smul₀ hnorm_ne] using
        (congrArg ((∑ j : Fin 4, ξ j ^ 2)⁻¹ • ·) hgram :
          (∑ j : Fin 4, ξ j ^ 2)⁻¹ • ((∑ j : Fin 4, ξ j ^ 2) • (EuclideanSpace.equiv (Fin 24) ℝ) u) =
            (∑ j : Fin 4, ξ j ^ 2)⁻¹ • ((∑ j : Fin 4, ξ j ^ 2) • (EuclideanSpace.equiv (Fin 24) ℝ) v))
    exact (EuclideanSpace.equiv (Fin 24) ℝ).injective heq
  let L : E24 →ₗ[ℝ] E24 := ∑ j : Fin 4, ξ j • (A24 j).toLinearMap
  have hL : (L : E24 → E24) = (fun v : E24 => ∑ j : Fin 4, ξ j • A24 j v) := by
    ext v
    simp [L]
  have hinjL : Function.Injective L := by
    rwa [hL]
  have hsurjL : Function.Surjective L := LinearMap.surjective_of_injective hinjL
  rw [hL] at hsurjL
  exact ⟨hinj, hsurjL⟩

theorem a24_symbol_zero_apply (v : E24) :
    (∑ j : Fin 4, (0 : Fin 4 → ℝ) j • A24 j v) = 0 := by
  simp

theorem a24_symbol_zero_not_injective :
    ¬ Function.Injective (fun v : E24 => ∑ j : Fin 4, (0 : Fin 4 → ℝ) j • A24 j v) := by
  intro hinj
  have h01 : (0 : E24) = EuclideanSpace.single (0 : Fin 24) (1 : ℝ) := by
    apply hinj
    simp
  have hval : (0 : E24) (0 : Fin 24) = EuclideanSpace.single (0 : Fin 24) (1 : ℝ) (0 : Fin 24) :=
    congr_fun h01 (0 : Fin 24)
  simp at hval

theorem a24_symbol_zero_not_bijective :
    ¬ Function.Bijective (fun v : E24 => ∑ j : Fin 4, (0 : Fin 4 → ℝ) j • A24 j v) :=
  fun hbij => a24_symbol_zero_not_injective hbij.1

/-- Consumer statement match (must elaborate unchanged, with the proofs above): U4b-2 applies exactly this. -/
example (hIR4 : ImpCutRegStatements773.InteriorRegularity4) :=
  ImpCutRegStatements773.interiorRegularity4Slab24_of hIR4 A24 a24_symbol_bijective V24 v24_contDiffOn

end HordRouteAU4b1aSymbolTransport826
