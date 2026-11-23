import CPhysUnit557Rows04_05Clearing272Entry
import CPhysUnit557ModeGroupSupport275
import CPhysUnit557RawResidualExpansion240
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557CorrectionGroupProducts275

theorem mode_group_zero_inv :
    CPhysUnit557Rows04_05Clearing272Entry.Inv
      (fun i => i.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX (0 : Fin 8))
      CPhysUnitLambda145.ModeM :=
  CPhysUnit557ModeGroupSupport275.literal_mode_group_support (0 : Fin 8)

theorem idx_disjoint : ∀ (g b : Fin 8) (r : Fin (24 + 24)),
    r.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX g →
    r.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX b → b = g := by
  decide

theorem idx_guard_false {g b : Fin 8} {r s : Fin (24 + 24)}
    (hr : r.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX g)
    (hs : s.val ∉ CPhysUnit557Rows04_05Clearing272Entry.IDX g) :
    ¬ (r.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX b ∧
       s.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX b) := by
  rintro ⟨hrb, hsb⟩
  have hbg : b = g := idx_disjoint g b r hr hrb
  exact hs (hbg ▸ hsb)

theorem inv_Cj (raw : Fin 8 → List (List (List ℚ))) (g k : Fin 8) :
    CPhysUnit557Rows04_05Clearing272Entry.Inv
      (fun i => i.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX g)
      (fun i j => ∑ b : Fin 8,
        if i.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX b ∧
           j.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX b then
          ((((((raw b).getD k.val []).getD
            ((CPhysUnit557Rows04_05Clearing272Entry.IDX b).idxOf i.val) []).getD
            ((CPhysUnit557Rows04_05Clearing272Entry.IDX b).idxOf j.val) 0) : ℚ) : ℝ)
        else 0) := by
  intro r s hr hs
  exact Finset.sum_eq_zero (fun b _ => if_neg (idx_guard_false hr hs))

theorem Cj_exterior_zero_one (raw : Fin 8 → List (List (List ℚ))) (k : Fin 8) :
    (fun i j : Fin (24 + 24) => ∑ b : Fin 8,
      if i.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX b ∧
         j.val ∈ CPhysUnit557Rows04_05Clearing272Entry.IDX b then
        ((((((raw b).getD k.val []).getD
          ((CPhysUnit557Rows04_05Clearing272Entry.IDX b).idxOf i.val) []).getD
          ((CPhysUnit557Rows04_05Clearing272Entry.IDX b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0) 0 1 = 0 :=
  inv_Cj raw 0 k 0 1 (by decide) (by decide)

theorem inv_weighted_sum {S : Fin (24 + 24) → Prop}
    (w : Fin 8 → ℝ) (F : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hF : ∀ l : Fin 8, CPhysUnit557Rows04_05Clearing272Entry.Inv S (F l)) :
    CPhysUnit557Rows04_05Clearing272Entry.Inv S (∑ l : Fin 8, w l • F l) := by
  intro r s hr hs
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero (fun l _ =>
    CPhysUnit557Rows04_05Clearing272Entry.inv_smul (w l) (hF l) r s hr hs)

theorem literal_correction_group_products
    (raw : Fin 8 → List (List (List ℚ))) (u v : Fin 8 → ℝ) (g : Fin 8) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let A48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := ∑ l : Fin 8, u l • Cj l;
    let B48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := ∑ l : Fin 8, v l • Cj l;
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) A48 ∧
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) B48 ∧
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) (Λ * A48 + A48 * Λ) ∧
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) (A48 * A48) := by
  intro idx Cj Λ A48 B48
  have hM : CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) CPhysUnitLambda145.ModeM :=
    CPhysUnit557ModeGroupSupport275.literal_mode_group_support g
  have hΛ : CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) Λ :=
    CPhysUnit557Rows04_05Clearing272Entry.inv_Lambda hM
  have hCj : ∀ l : Fin 8, CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) (Cj l) :=
    fun l => inv_Cj raw g l
  have hA : CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) A48 :=
    inv_weighted_sum u Cj hCj
  have hB : CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) B48 :=
    inv_weighted_sum v Cj hCj
  refine ⟨hA, hB, ?_, ?_⟩
  · exact CPhysUnit557Rows04_05Clearing272Entry.inv_add
      (CPhysUnit557Rows04_05Clearing272Entry.inv_mul hΛ hA)
      (CPhysUnit557Rows04_05Clearing272Entry.inv_mul hA hΛ)
  · exact CPhysUnit557Rows04_05Clearing272Entry.inv_mul hA hA

end CPhysUnit557CorrectionGroupProducts275
