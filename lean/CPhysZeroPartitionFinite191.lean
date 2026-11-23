import CPhysZeroScaledFullSeparation185
set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysZeroPartitionFinite191
noncomputable def kappa0 : Fin 8 → Fin 48 := ![0, 1, 2, 3, 24, 25, 26, 27]
noncomputable def kappa1 : Fin 4 → Fin 48 := ![4, 5, 28, 29]
noncomputable def kappa2 : Fin 4 → Fin 48 := ![6, 7, 30, 31]
noncomputable def kappa3 : Fin 8 → Fin 48 := ![8, 9, 10, 11, 32, 33, 34, 35]
noncomputable def kappa4 : Fin 4 → Fin 48 := ![12, 13, 36, 37]
noncomputable def kappa5 : Fin 8 → Fin 48 := ![14, 15, 16, 17, 38, 39, 40, 41]
noncomputable def kappa6 : Fin 4 → Fin 48 := ![18, 19, 42, 43]
noncomputable def kappa7 : Fin 8 → Fin 48 := ![20, 21, 22, 23, 44, 45, 46, 47]
noncomputable def pi : Fin 48 → Fin 48 := ![0, 1, 2, 3, 24, 25, 26, 27, 4, 5, 28, 29, 6, 7, 30, 31, 8, 9, 10, 11, 32, 33, 34, 35, 12, 13, 36, 37, 14, 15, 16, 17, 38, 39, 40, 41, 18, 19, 42, 43, 20, 21, 22, 23, 44, 45, 46, 47]
noncomputable def inv : Fin 48 → Fin 48 := ![0, 1, 2, 3, 8, 9, 12, 13, 16, 17, 18, 19, 24, 25, 28, 29, 30, 31, 36, 37, 40, 41, 42, 43, 4, 5, 6, 7, 10, 11, 14, 15, 20, 21, 22, 23, 26, 27, 32, 33, 34, 35, 38, 39, 44, 45, 46, 47]
theorem inv_pi : ∀ i, inv (pi i) = i := by decide
theorem pi_inv : ∀ i, pi (inv i) = i := by decide
noncomputable def perm : Fin 48 ≃ Fin 48 :=
  ⟨pi, inv, inv_pi, pi_inv⟩
noncomputable def tag : Fin 48 → Fin 8 :=
  fun i => Fin.addCases CPhysZeroFixedCorrection169Application.blockIndex
    CPhysZeroFixedCorrection169Application.blockIndex i
theorem tag_kappa0 : ∀ a, tag (kappa0 a) = 0 := by decide
theorem tag_kappa1 : ∀ a, tag (kappa1 a) = 1 := by decide
theorem tag_kappa2 : ∀ a, tag (kappa2 a) = 2 := by decide
theorem tag_kappa3 : ∀ a, tag (kappa3 a) = 3 := by decide
theorem tag_kappa4 : ∀ a, tag (kappa4 a) = 4 := by decide
theorem tag_kappa5 : ∀ a, tag (kappa5 a) = 5 := by decide
theorem tag_kappa6 : ∀ a, tag (kappa6 a) = 6 := by decide
theorem tag_kappa7 : ∀ a, tag (kappa7 a) = 7 := by decide
theorem sum_partition (f : Fin 48 → ℝ) :
  (∑ i, f i) =
    (∑ a : Fin 8, f (kappa0 a)) +
    (∑ a : Fin 4, f (kappa1 a)) +
    (∑ a : Fin 4, f (kappa2 a)) +
    (∑ a : Fin 8, f (kappa3 a)) +
    (∑ a : Fin 4, f (kappa4 a)) +
    (∑ a : Fin 8, f (kappa5 a)) +
    (∑ a : Fin 4, f (kappa6 a)) +
    (∑ a : Fin 8, f (kappa7 a)) := by
  rw [← perm.sum_comp f]
  change (∑ i, f (pi i)) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, pi,
    kappa0, kappa1, kappa2, kappa3, kappa4, kappa5, kappa6, kappa7, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  abel
theorem quadratic_partition (Z : Matrix (Fin 48) (Fin 48) ℝ)
    (hZ : ∀ i j, tag i ≠ tag j → Z i j = 0) (x : Fin 48 → ℝ) :
  (∑ i, ∑ j, (1600 : ℝ) * Z i j * x i * x j) =
    (∑ a : Fin 8, ∑ b : Fin 8, (1600 : ℝ) * Z (kappa0 a) (kappa0 b) * x (kappa0 a) * x (kappa0 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4, (1600 : ℝ) * Z (kappa1 a) (kappa1 b) * x (kappa1 a) * x (kappa1 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4, (1600 : ℝ) * Z (kappa2 a) (kappa2 b) * x (kappa2 a) * x (kappa2 b)) +
    (∑ a : Fin 8, ∑ b : Fin 8, (1600 : ℝ) * Z (kappa3 a) (kappa3 b) * x (kappa3 a) * x (kappa3 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4, (1600 : ℝ) * Z (kappa4 a) (kappa4 b) * x (kappa4 a) * x (kappa4 b)) +
    (∑ a : Fin 8, ∑ b : Fin 8, (1600 : ℝ) * Z (kappa5 a) (kappa5 b) * x (kappa5 a) * x (kappa5 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4, (1600 : ℝ) * Z (kappa6 a) (kappa6 b) * x (kappa6 a) * x (kappa6 b)) +
    (∑ a : Fin 8, ∑ b : Fin 8, (1600 : ℝ) * Z (kappa7 a) (kappa7 b) * x (kappa7 a) * x (kappa7 b)) := by
  have off01 (a : Fin 8) (b : Fin 4) : Z (kappa0 a) (kappa1 b) = 0 :=
    hZ _ _ (by rw [tag_kappa0, tag_kappa1]; decide)
  have off02 (a : Fin 8) (b : Fin 4) : Z (kappa0 a) (kappa2 b) = 0 :=
    hZ _ _ (by rw [tag_kappa0, tag_kappa2]; decide)
  have off03 (a : Fin 8) (b : Fin 8) : Z (kappa0 a) (kappa3 b) = 0 :=
    hZ _ _ (by rw [tag_kappa0, tag_kappa3]; decide)
  have off04 (a : Fin 8) (b : Fin 4) : Z (kappa0 a) (kappa4 b) = 0 :=
    hZ _ _ (by rw [tag_kappa0, tag_kappa4]; decide)
  have off05 (a : Fin 8) (b : Fin 8) : Z (kappa0 a) (kappa5 b) = 0 :=
    hZ _ _ (by rw [tag_kappa0, tag_kappa5]; decide)
  have off06 (a : Fin 8) (b : Fin 4) : Z (kappa0 a) (kappa6 b) = 0 :=
    hZ _ _ (by rw [tag_kappa0, tag_kappa6]; decide)
  have off07 (a : Fin 8) (b : Fin 8) : Z (kappa0 a) (kappa7 b) = 0 :=
    hZ _ _ (by rw [tag_kappa0, tag_kappa7]; decide)
  have off10 (a : Fin 4) (b : Fin 8) : Z (kappa1 a) (kappa0 b) = 0 :=
    hZ _ _ (by rw [tag_kappa1, tag_kappa0]; decide)
  have off12 (a : Fin 4) (b : Fin 4) : Z (kappa1 a) (kappa2 b) = 0 :=
    hZ _ _ (by rw [tag_kappa1, tag_kappa2]; decide)
  have off13 (a : Fin 4) (b : Fin 8) : Z (kappa1 a) (kappa3 b) = 0 :=
    hZ _ _ (by rw [tag_kappa1, tag_kappa3]; decide)
  have off14 (a : Fin 4) (b : Fin 4) : Z (kappa1 a) (kappa4 b) = 0 :=
    hZ _ _ (by rw [tag_kappa1, tag_kappa4]; decide)
  have off15 (a : Fin 4) (b : Fin 8) : Z (kappa1 a) (kappa5 b) = 0 :=
    hZ _ _ (by rw [tag_kappa1, tag_kappa5]; decide)
  have off16 (a : Fin 4) (b : Fin 4) : Z (kappa1 a) (kappa6 b) = 0 :=
    hZ _ _ (by rw [tag_kappa1, tag_kappa6]; decide)
  have off17 (a : Fin 4) (b : Fin 8) : Z (kappa1 a) (kappa7 b) = 0 :=
    hZ _ _ (by rw [tag_kappa1, tag_kappa7]; decide)
  have off20 (a : Fin 4) (b : Fin 8) : Z (kappa2 a) (kappa0 b) = 0 :=
    hZ _ _ (by rw [tag_kappa2, tag_kappa0]; decide)
  have off21 (a : Fin 4) (b : Fin 4) : Z (kappa2 a) (kappa1 b) = 0 :=
    hZ _ _ (by rw [tag_kappa2, tag_kappa1]; decide)
  have off23 (a : Fin 4) (b : Fin 8) : Z (kappa2 a) (kappa3 b) = 0 :=
    hZ _ _ (by rw [tag_kappa2, tag_kappa3]; decide)
  have off24 (a : Fin 4) (b : Fin 4) : Z (kappa2 a) (kappa4 b) = 0 :=
    hZ _ _ (by rw [tag_kappa2, tag_kappa4]; decide)
  have off25 (a : Fin 4) (b : Fin 8) : Z (kappa2 a) (kappa5 b) = 0 :=
    hZ _ _ (by rw [tag_kappa2, tag_kappa5]; decide)
  have off26 (a : Fin 4) (b : Fin 4) : Z (kappa2 a) (kappa6 b) = 0 :=
    hZ _ _ (by rw [tag_kappa2, tag_kappa6]; decide)
  have off27 (a : Fin 4) (b : Fin 8) : Z (kappa2 a) (kappa7 b) = 0 :=
    hZ _ _ (by rw [tag_kappa2, tag_kappa7]; decide)
  have off30 (a : Fin 8) (b : Fin 8) : Z (kappa3 a) (kappa0 b) = 0 :=
    hZ _ _ (by rw [tag_kappa3, tag_kappa0]; decide)
  have off31 (a : Fin 8) (b : Fin 4) : Z (kappa3 a) (kappa1 b) = 0 :=
    hZ _ _ (by rw [tag_kappa3, tag_kappa1]; decide)
  have off32 (a : Fin 8) (b : Fin 4) : Z (kappa3 a) (kappa2 b) = 0 :=
    hZ _ _ (by rw [tag_kappa3, tag_kappa2]; decide)
  have off34 (a : Fin 8) (b : Fin 4) : Z (kappa3 a) (kappa4 b) = 0 :=
    hZ _ _ (by rw [tag_kappa3, tag_kappa4]; decide)
  have off35 (a : Fin 8) (b : Fin 8) : Z (kappa3 a) (kappa5 b) = 0 :=
    hZ _ _ (by rw [tag_kappa3, tag_kappa5]; decide)
  have off36 (a : Fin 8) (b : Fin 4) : Z (kappa3 a) (kappa6 b) = 0 :=
    hZ _ _ (by rw [tag_kappa3, tag_kappa6]; decide)
  have off37 (a : Fin 8) (b : Fin 8) : Z (kappa3 a) (kappa7 b) = 0 :=
    hZ _ _ (by rw [tag_kappa3, tag_kappa7]; decide)
  have off40 (a : Fin 4) (b : Fin 8) : Z (kappa4 a) (kappa0 b) = 0 :=
    hZ _ _ (by rw [tag_kappa4, tag_kappa0]; decide)
  have off41 (a : Fin 4) (b : Fin 4) : Z (kappa4 a) (kappa1 b) = 0 :=
    hZ _ _ (by rw [tag_kappa4, tag_kappa1]; decide)
  have off42 (a : Fin 4) (b : Fin 4) : Z (kappa4 a) (kappa2 b) = 0 :=
    hZ _ _ (by rw [tag_kappa4, tag_kappa2]; decide)
  have off43 (a : Fin 4) (b : Fin 8) : Z (kappa4 a) (kappa3 b) = 0 :=
    hZ _ _ (by rw [tag_kappa4, tag_kappa3]; decide)
  have off45 (a : Fin 4) (b : Fin 8) : Z (kappa4 a) (kappa5 b) = 0 :=
    hZ _ _ (by rw [tag_kappa4, tag_kappa5]; decide)
  have off46 (a : Fin 4) (b : Fin 4) : Z (kappa4 a) (kappa6 b) = 0 :=
    hZ _ _ (by rw [tag_kappa4, tag_kappa6]; decide)
  have off47 (a : Fin 4) (b : Fin 8) : Z (kappa4 a) (kappa7 b) = 0 :=
    hZ _ _ (by rw [tag_kappa4, tag_kappa7]; decide)
  have off50 (a : Fin 8) (b : Fin 8) : Z (kappa5 a) (kappa0 b) = 0 :=
    hZ _ _ (by rw [tag_kappa5, tag_kappa0]; decide)
  have off51 (a : Fin 8) (b : Fin 4) : Z (kappa5 a) (kappa1 b) = 0 :=
    hZ _ _ (by rw [tag_kappa5, tag_kappa1]; decide)
  have off52 (a : Fin 8) (b : Fin 4) : Z (kappa5 a) (kappa2 b) = 0 :=
    hZ _ _ (by rw [tag_kappa5, tag_kappa2]; decide)
  have off53 (a : Fin 8) (b : Fin 8) : Z (kappa5 a) (kappa3 b) = 0 :=
    hZ _ _ (by rw [tag_kappa5, tag_kappa3]; decide)
  have off54 (a : Fin 8) (b : Fin 4) : Z (kappa5 a) (kappa4 b) = 0 :=
    hZ _ _ (by rw [tag_kappa5, tag_kappa4]; decide)
  have off56 (a : Fin 8) (b : Fin 4) : Z (kappa5 a) (kappa6 b) = 0 :=
    hZ _ _ (by rw [tag_kappa5, tag_kappa6]; decide)
  have off57 (a : Fin 8) (b : Fin 8) : Z (kappa5 a) (kappa7 b) = 0 :=
    hZ _ _ (by rw [tag_kappa5, tag_kappa7]; decide)
  have off60 (a : Fin 4) (b : Fin 8) : Z (kappa6 a) (kappa0 b) = 0 :=
    hZ _ _ (by rw [tag_kappa6, tag_kappa0]; decide)
  have off61 (a : Fin 4) (b : Fin 4) : Z (kappa6 a) (kappa1 b) = 0 :=
    hZ _ _ (by rw [tag_kappa6, tag_kappa1]; decide)
  have off62 (a : Fin 4) (b : Fin 4) : Z (kappa6 a) (kappa2 b) = 0 :=
    hZ _ _ (by rw [tag_kappa6, tag_kappa2]; decide)
  have off63 (a : Fin 4) (b : Fin 8) : Z (kappa6 a) (kappa3 b) = 0 :=
    hZ _ _ (by rw [tag_kappa6, tag_kappa3]; decide)
  have off64 (a : Fin 4) (b : Fin 4) : Z (kappa6 a) (kappa4 b) = 0 :=
    hZ _ _ (by rw [tag_kappa6, tag_kappa4]; decide)
  have off65 (a : Fin 4) (b : Fin 8) : Z (kappa6 a) (kappa5 b) = 0 :=
    hZ _ _ (by rw [tag_kappa6, tag_kappa5]; decide)
  have off67 (a : Fin 4) (b : Fin 8) : Z (kappa6 a) (kappa7 b) = 0 :=
    hZ _ _ (by rw [tag_kappa6, tag_kappa7]; decide)
  have off70 (a : Fin 8) (b : Fin 8) : Z (kappa7 a) (kappa0 b) = 0 :=
    hZ _ _ (by rw [tag_kappa7, tag_kappa0]; decide)
  have off71 (a : Fin 8) (b : Fin 4) : Z (kappa7 a) (kappa1 b) = 0 :=
    hZ _ _ (by rw [tag_kappa7, tag_kappa1]; decide)
  have off72 (a : Fin 8) (b : Fin 4) : Z (kappa7 a) (kappa2 b) = 0 :=
    hZ _ _ (by rw [tag_kappa7, tag_kappa2]; decide)
  have off73 (a : Fin 8) (b : Fin 8) : Z (kappa7 a) (kappa3 b) = 0 :=
    hZ _ _ (by rw [tag_kappa7, tag_kappa3]; decide)
  have off74 (a : Fin 8) (b : Fin 4) : Z (kappa7 a) (kappa4 b) = 0 :=
    hZ _ _ (by rw [tag_kappa7, tag_kappa4]; decide)
  have off75 (a : Fin 8) (b : Fin 8) : Z (kappa7 a) (kappa5 b) = 0 :=
    hZ _ _ (by rw [tag_kappa7, tag_kappa5]; decide)
  have off76 (a : Fin 8) (b : Fin 4) : Z (kappa7 a) (kappa6 b) = 0 :=
    hZ _ _ (by rw [tag_kappa7, tag_kappa6]; decide)
  simp only [sum_partition, Finset.sum_add_distrib]
  simp only [off01, off02, off03, off04, off05, off06, off07, off10, off12, off13, off14, off15, off16, off17, off20, off21, off23, off24, off25, off26, off27, off30, off31, off32, off34, off35, off36, off37, off40, off41, off42, off43, off45, off46, off47, off50, off51, off52, off53, off54, off56, off57, off60, off61, off62, off63, off64, off65, off67, off70, off71, off72, off73, off74, off75, off76, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
end CPhysZeroPartitionFinite191
