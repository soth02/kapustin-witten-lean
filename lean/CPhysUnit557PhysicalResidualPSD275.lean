import MW43Dense18CorrespondenceAssembly659
import CPhysUnit557DenseRows19Polynomial285
import CPhysUnit557DenseRows20Polynomial275
import S57R656Target
import CPhysUnit557DenseRow09RealPolynomial280
import CPhysUnit557CrossGroupPolynomialEquality377
import CPhysUnit557DenseRows01Polynomial275
import MW43Dense14Selector665
import CPhysUnit557DenseRows11Polynomial279
import CPhysUnit557DenseRows10Polynomial279
import MW43Dense15Selector663
import CPhysHalfAngleChart144
import CPhysUnit557Rows06_07Clearing272
import CPhysUnit557Row08Completion280
import CPhysUnit557DenseRow09ImagPolynomial280
import CPhysUnit557DenseRows12Polynomial278
import CPhysUnit557DenseRows13Polynomial278
import CPhysUnit557Rows20_21Importer274
import CPhysUnit557Rows22_23Physical274
import CPhysUnit557DenseRows16Polynomial275
import CPhysUnit557DenseRows17Polynomial275
import CPhysUnit557PolynomialClearing275
import CPhysUnit557Row02RRPolynomial307
import RIAlgebra
import CPhysUnit557Row02IRPolynomial307
import CPhysUnit557Row02IIPolynomial307
import CPhysUnit557Row03RIPolynomial309
import CPhysUnit557Row03IRPolynomial309
import CPhysUnit557Row03RRPolynomial309
import CPhysUnit557Row03IIPolynomial309
import Dense04Entries4
import Dense04Entries28
import CPhysUnit557DenseRows05Polynomial275
import CPhysUnit557ConcreteCorrection239Values
import CPhysUnit557FullPolynomialPSD239
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557PhysicalResidualPSD275
private theorem poly_clearing_nonphys (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) :
    CPhysUnit557Rows22_23Clearing272.μ z * CPhysUnit557Rows22_23Clearing272.H (2 * z / (1 + z ^ 2)) i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j :=
  CPhysUnit557PolynomialClearing275.literal_unit557_polynomial_clearing CPhysUnit557DenseRows04Polynomial275.Cj z hz0 hz1 i j

private theorem cross_group_eq (z : ℝ) (i j : Fin (24 + 24))
    (hG : ¬ ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j :=
  CPhysUnit557CrossGroupPolynomialEquality377.literal_cross_group_polynomial_equality CPhysUnit557DenseRows04Polynomial275.rawData z i j hG

private theorem mem_group_row_02 (j : Fin (24 + 24))
    (hG : ∃ g : Fin 8, (2 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g) :
    j.val ∈ ([2, 4, 11, 12, 19] : List ℕ) ∨ j.val ∈ ([25, 29, 34, 39, 44] : List ℕ) := by
  rcases hG with ⟨g, hg2, hj⟩
  have hg : g = 2 := by
    fin_cases g <;> first | rfl | (exfalso; revert hg2; decide)
  subst hg
  change j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  tauto

private theorem mem_group_row_26 (j : Fin (24 + 24))
    (hG : ∃ g : Fin 8, (26 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g) :
    j.val ∈ ([1, 5, 10, 15, 20] : List ℕ) ∨ j.val ∈ ([26, 28, 35, 36, 43] : List ℕ) := by
  rcases hG with ⟨g, hg26, hj⟩
  have hg : g = 1 := by
    fin_cases g <;> first | rfl | (exfalso; revert hg26; decide)
  subst hg
  change j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  tauto

private theorem mem_group_row_03 (j : Fin (24 + 24))
    (hG : ∃ g : Fin 8, (3 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g) :
    j.val ∈ ([3, 13, 17, 18] : List ℕ) ∨ j.val ∈ ([24, 33, 38, 40] : List ℕ) := by
  rcases hG with ⟨g, hg3, hj⟩
  have hg : g = 3 := by
    fin_cases g <;> first | rfl | (exfalso; revert hg3; decide)
  subst hg
  change j.val ∈ ([3, 13, 17, 18, 24, 33, 38, 40] : List ℕ) at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  tauto

private theorem mem_group_row_27 (j : Fin (24 + 24))
    (hG : ∃ g : Fin 8, (27 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g) :
    j.val ∈ ([0, 9, 14, 16] : List ℕ) ∨ j.val ∈ ([27, 37, 41, 42] : List ℕ) := by
  rcases hG with ⟨g, hg27, hj⟩
  have hg : g = 0 := by
    fin_cases g <;> first | rfl | (exfalso; revert hg27; decide)
  subst hg
  change j.val ∈ ([0, 9, 14, 16, 27, 37, 41, 42] : List ℕ) at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  tauto

private theorem mem_group_row_04 (j : Fin (24 + 24))
    (hG : ∃ g : Fin 8, (4 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g) :
    j = 2 ∨ j = 4 ∨ j = 11 ∨ j = 12 ∨ j = 19 ∨
    j = 25 ∨ j = 29 ∨ j = 34 ∨ j = 39 ∨ j = 44 := by
  rcases hG with ⟨g, h4, hj⟩
  have hg : g = 2 := by
    fin_cases g <;> first | rfl | (exfalso; revert h4; decide)
  subst hg
  change j.val ∈ ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44] : List ℕ) at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp only [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  norm_num
  exact hj

private theorem mem_group_row_28 (j : Fin (24 + 24))
    (hG : ∃ g : Fin 8, (28 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g) :
    j = 1 ∨ j = 5 ∨ j = 10 ∨ j = 15 ∨ j = 20 ∨
    j = 26 ∨ j = 28 ∨ j = 35 ∨ j = 36 ∨ j = 43 := by
  rcases hG with ⟨g, h28, hj⟩
  have hg : g = 1 := by
    fin_cases g <;> first | rfl | (exfalso; revert h28; decide)
  subst hg
  change j.val ∈ ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43] : List ℕ) at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp only [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  norm_num
  exact hj

private theorem dense_row_00_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 0 ∨ i.val = 24) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows00Polynomial275.literal_unit557_dense_row_00 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_01_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 1 ∨ i.val = 25) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows01Polynomial275.literal_unit557_dense_row_01 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_02_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 2 ∨ i.val = 26) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · rcases hi with hi2 | hi26
    · have hG2 : ∃ g : Fin 8, (2 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g := by simpa [hi2] using hG
      rcases mem_group_row_02 j hG2 with hj | hj
      · exact CPhysUnit557Row02RRPolynomial307.literal_unit557_row02_rr_entries z i j hi2 hj hG
      · exact CPhysUnit557Row02RIPolynomial307.literal_unit557_row02_ri_entries z i j hi2 hj hG
    · have hG26 : ∃ g : Fin 8, (26 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g := by simpa [hi26] using hG
      rcases mem_group_row_26 j hG26 with hj | hj
      · exact CPhysUnit557Row02IRPolynomial307.literal_unit557_row02_ir_entries z i j hi26 hj hG
      · exact CPhysUnit557Row02IIPolynomial307.literal_unit557_row02_ii_entries z i j hi26 hj hG
  · exact cross_group_eq z i j hG

private theorem dense_row_03_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 3 ∨ i.val = 27) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · rcases hi with hi3 | hi27
    · have hG3 : ∃ g : Fin 8, (3 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g := by simpa [hi3] using hG
      rcases mem_group_row_03 j hG3 with hj | hj
      · exact CPhysUnit557Row03RRPolynomial309.literal_unit557_row_03_rr z i j hi3 hj hG
      · exact CPhysUnit557Row03RIPolynomial309.literal_unit557_row_03_ri z i j hi3 hj hG
    · have hG27 : ∃ g : Fin 8, (27 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g := by simpa [hi27] using hG
      rcases mem_group_row_27 j hG27 with hj | hj
      · exact CPhysUnit557Row03IRPolynomial309.literal_unit557_row_03_ir z i j hi27 hj hG
      · exact CPhysUnit557Row03IIPolynomial309.literal_unit557_row_03_ii z i j hi27 hj hG
  · exact cross_group_eq z i j hG

private theorem dense_row_04_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 4 ∨ i.val = 28) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · rcases hi with hi4 | hi28
    · have hi_eq : i = 4 := Fin.ext hi4
      have hG4 : ∃ g : Fin 8, (4 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g := by simpa [hi4] using hG
      subst hi_eq
      rcases mem_group_row_04 j hG4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_2 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_4 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_11 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_12 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_19 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_25 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_29 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_34 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_39 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_4_44 z
    · have hi_eq : i = 28 := Fin.ext hi28
      have hG28 : ∃ g : Fin 8, (28 : ℕ) ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g := by simpa [hi28] using hG
      subst hi_eq
      rcases mem_group_row_28 j hG28 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_1 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_5 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_10 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_15 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_20 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_26 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_28 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_35 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_36 z
      · exact CPhysUnit557DenseRows04Polynomial275.entry_28_43 z
  · exact cross_group_eq z i j hG

private theorem dense_row_05_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 5 ∨ i.val = 29) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows05Polynomial275.literal_unit557_dense_row_05 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_09_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 9 ∨ i.val = 33) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · rcases hi with hi9 | hi33
    · exact CPhysUnit557DenseRow09RealPolynomial280.literal_unit557_dense_row_09_real z i j hi9 hG
    · exact CPhysUnit557DenseRow09ImagPolynomial280.literal_unit557_dense_row_09_imaginary z i j hi33 hG
  · exact cross_group_eq z i j hG

private theorem dense_row_10_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 10 ∨ i.val = 34) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows10Polynomial279.literal_unit557_dense_row_10 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_11_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 11 ∨ i.val = 35) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows11Polynomial279.literal_unit557_dense_row_11 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_12_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 12 ∨ i.val = 36) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows12Polynomial278.literal_unit557_dense_row_12 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_13_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 13 ∨ i.val = 37) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows13Polynomial278.literal_unit557_dense_row_13 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_14_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 14 ∨ i.val = 38) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact MW43Dense14Selector665.literal_unit557_dense_row_14 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_15_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 15 ∨ i.val = 39) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact MW43Dense15Selector663.literal_unit557_dense_row_15 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_16_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 16 ∨ i.val = 40) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows16Polynomial275.literal_unit557_dense_row_16 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_17_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 17 ∨ i.val = 41) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows17Polynomial275.literal_unit557_dense_row_17 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_18_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 18 ∨ i.val = 42) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact MW43Dense18CorrespondenceAssembly659.literal_unit557_dense_row_18 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_19_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 19 ∨ i.val = 43) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows19Polynomial285.literal_unit557_dense_row_19 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem dense_row_20_eq (z : ℝ) (i j : Fin (24 + 24)) (hi : i.val = 20 ∨ i.val = 44) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557DenseRows04Polynomial275.Pc z i j := by
  by_cases hG : ∃ g : Fin 8, i.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g ∧ j.val ∈ CPhysUnit557DenseRows04Polynomial275.groups g
  · exact CPhysUnit557DenseRows20Polynomial275.literal_unit557_dense_row_20 z i j hi hG
  · exact cross_group_eq z i j hG

private theorem phys_row_06_eq (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 6 ∨ i.val = 30) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557Rows22_23Clearing272.μ z * CPhysUnit557Rows22_23Clearing272.H (2 * z / (1 + z ^ 2)) i j :=
  CPhysUnit557Rows06_07Clearing272.literal_unit557_row_06 z hz0 hz1 i j hi

private theorem phys_row_07_eq (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 7 ∨ i.val = 31) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557Rows22_23Clearing272.μ z * CPhysUnit557Rows22_23Clearing272.H (2 * z / (1 + z ^ 2)) i j :=
  CPhysUnit557Rows06_07Clearing272.literal_unit557_row_07 z hz0 hz1 i j hi

private theorem phys_row_08_eq (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 8 ∨ i.val = 32) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557Rows22_23Clearing272.μ z * CPhysUnit557Rows22_23Clearing272.H (2 * z / (1 + z ^ 2)) i j :=
  CPhysUnit557Row08Completion280.literal_unit557_row_08 z hz0 hz1 i j hi

private theorem phys_row_21_eq (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 21 ∨ i.val = 45) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557Rows22_23Clearing272.μ z * CPhysUnit557Rows22_23Clearing272.H (2 * z / (1 + z ^ 2)) i j :=
  CPhysUnit557Rows20_21Importer274.import_row_21 z hz0 hz1 i j hi

private theorem entry_clearing_all (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) :
    CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557Rows22_23Clearing272.μ z * CPhysUnit557Rows22_23Clearing272.H (2 * z / (1 + z ^ 2)) i j := by
  fin_cases i
  · exact (dense_row_00_eq z 0 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 0 j).symm
  · exact (dense_row_01_eq z 1 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 1 j).symm
  · exact (dense_row_02_eq z 2 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 2 j).symm
  · exact (dense_row_03_eq z 3 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 3 j).symm
  · exact (dense_row_04_eq z 4 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 4 j).symm
  · exact (dense_row_05_eq z 5 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 5 j).symm
  · exact phys_row_06_eq z hz0 hz1 6 j (Or.inl rfl)
  · exact phys_row_07_eq z hz0 hz1 7 j (Or.inl rfl)
  · exact phys_row_08_eq z hz0 hz1 8 j (Or.inl rfl)
  · exact (dense_row_09_eq z 9 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 9 j).symm
  · exact (dense_row_10_eq z 10 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 10 j).symm
  · exact (dense_row_11_eq z 11 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 11 j).symm
  · exact (dense_row_12_eq z 12 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 12 j).symm
  · exact (dense_row_13_eq z 13 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 13 j).symm
  · exact (dense_row_14_eq z 14 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 14 j).symm
  · exact (dense_row_15_eq z 15 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 15 j).symm
  · exact (dense_row_16_eq z 16 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 16 j).symm
  · exact (dense_row_17_eq z 17 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 17 j).symm
  · exact (dense_row_18_eq z 18 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 18 j).symm
  · exact (dense_row_19_eq z 19 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 19 j).symm
  · exact (dense_row_20_eq z 20 j (Or.inl rfl)).trans (poly_clearing_nonphys z hz0 hz1 20 j).symm
  · exact phys_row_21_eq z hz0 hz1 21 j (Or.inl rfl)
  · exact CPhysUnit557Rows22_23Clearing272.physical_row_22 z hz0 hz1 j
  · exact CPhysUnit557Rows22_23Clearing272.physical_row_23 z hz0 hz1 j
  · exact (dense_row_00_eq z 24 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 24 j).symm
  · exact (dense_row_01_eq z 25 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 25 j).symm
  · exact (dense_row_02_eq z 26 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 26 j).symm
  · exact (dense_row_03_eq z 27 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 27 j).symm
  · exact (dense_row_04_eq z 28 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 28 j).symm
  · exact (dense_row_05_eq z 29 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 29 j).symm
  · exact phys_row_06_eq z hz0 hz1 30 j (Or.inr rfl)
  · exact phys_row_07_eq z hz0 hz1 31 j (Or.inr rfl)
  · exact phys_row_08_eq z hz0 hz1 32 j (Or.inr rfl)
  · exact (dense_row_09_eq z 33 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 33 j).symm
  · exact (dense_row_10_eq z 34 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 34 j).symm
  · exact (dense_row_11_eq z 35 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 35 j).symm
  · exact (dense_row_12_eq z 36 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 36 j).symm
  · exact (dense_row_13_eq z 37 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 37 j).symm
  · exact (dense_row_14_eq z 38 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 38 j).symm
  · exact (dense_row_15_eq z 39 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 39 j).symm
  · exact (dense_row_16_eq z 40 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 40 j).symm
  · exact (dense_row_17_eq z 41 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 41 j).symm
  · exact (dense_row_18_eq z 42 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 42 j).symm
  · exact (dense_row_19_eq z 43 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 43 j).symm
  · exact (dense_row_20_eq z 44 j (Or.inr rfl)).trans (poly_clearing_nonphys z hz0 hz1 44 j).symm
  · exact phys_row_21_eq z hz0 hz1 45 j (Or.inr rfl)
  · exact CPhysUnit557Rows22_23Clearing272.physical_row_46 z hz0 hz1 j
  · exact CPhysUnit557Rows22_23Clearing272.physical_row_47 z hz0 hz1 j

private theorem quad_psd_of_z (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (x : Fin (24 + 24) → ℝ) :
    0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24), CPhysUnit557Rows22_23Clearing272.Q z i j * x i * x j :=
  CPhysUnit557FullPolynomialPSD239.literal_unit557_full_normalized_polynomial_psd
    z (le_of_lt hz0) (le_of_lt hz1) x

private theorem mu0_pos (z : ℝ) (hz0 : 0 < z) : 0 < CPhysUnit557Rows22_23Clearing272.μ z := by
  change 0 < 4 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2 * (1 + z ^ 2) ^ 18
  positivity

private theorem h0_quad_psd (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (x : Fin (24 + 24) → ℝ) :
    0 ≤ ∑ i : Fin (24 + 24), x i * ((CPhysUnit557Rows22_23Clearing272.H h).mulVec x) i := by
  have hchart := CPhysHalfAngleChart144.half_angle_inverse h hh0 hh1
  set z : ℝ := h / (1 + Real.sqrt (1 - h ^ 2))
  have hz0 : 0 < z := hchart.1
  have hz1 : z < 1 := hchart.2.1
  have hz_eq : 2 * z / (1 + z ^ 2) = h := hchart.2.2
  have hQ_psd : 0 ≤ ∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24), CPhysUnit557Rows22_23Clearing272.Q z i j * x i * x j :=
    quad_psd_of_z z hz0 hz1 x
  have h_ident :
      (∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24), CPhysUnit557Rows22_23Clearing272.Q z i j * x i * x j) =
        CPhysUnit557Rows22_23Clearing272.μ z * (∑ i : Fin (24 + 24), x i * ((CPhysUnit557Rows22_23Clearing272.H h).mulVec x) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h_entry : CPhysUnit557Rows22_23Clearing272.Q z i j = CPhysUnit557Rows22_23Clearing272.μ z * CPhysUnit557Rows22_23Clearing272.H h i j := by
      rw [← hz_eq]
      exact entry_clearing_all z hz0 hz1 i j
    rw [h_entry]
    ring
  rw [h_ident] at hQ_psd
  exact nonneg_of_mul_nonneg_right hQ_psd (mu0_pos z hz0)

theorem literal_unit557_physical_residual_psd :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let raw : Fin 8 → List (List (List ℚ)) := ![[
      [
        [(-25061/1000000), (27071/250000), (-22527/200000), (22527/200000), (25061/1000000), (-22527/200000), (-22527/200000), (27071/250000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000), (-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000)],
        [(25061/1000000), (-27071/250000), (22527/200000), (-22527/200000), (-25061/1000000), (22527/200000), (22527/200000), (-27071/250000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000), (22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000)],
        [(27071/250000), (134731/500000), (-25911/1000000), (25911/1000000), (-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000)]
      ],
      [
        [(59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500), (-59509/1000000), (4213/62500), (4213/62500), (-214281/1000000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-4213/62500), (48017/200000), (-26939/200000), (26939/200000), (4213/62500), (-26939/200000), (-26939/200000), (48017/200000)],
        [(-59509/1000000), (214281/1000000), (-4213/62500), (4213/62500), (59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(4213/62500), (-48017/200000), (26939/200000), (-26939/200000), (-4213/62500), (26939/200000), (26939/200000), (-48017/200000)],
        [(-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000), (214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000)]
      ],
      [
        [(26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000), (-26619/1000000), (5047/500000), (5047/500000), (-33713/1000000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000), (5047/500000), (246317/1000000), (246317/1000000), (-58747/125000)],
        [(-26619/1000000), (33713/1000000), (-5047/500000), (5047/500000), (26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(5047/500000), (58747/125000), (-246317/1000000), (246317/1000000), (-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000)],
        [(-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000), (33713/1000000), (58747/125000), (58747/125000), (-431311/500000)]
      ],
      [
        [(12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000), (-12507/1000000), (44533/1000000), (44533/1000000), (-59857/1000000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000), (44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000)],
        [(-12507/1000000), (59857/1000000), (-44533/1000000), (44533/1000000), (12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000), (-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000)],
        [(-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000), (59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000)]
      ],
      [
        [(-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000), (1167/250000), (-16459/1000000), (-16459/1000000), (72843/1000000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000), (-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000)],
        [(1167/250000), (-72843/1000000), (16459/1000000), (-16459/1000000), (-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000), (16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000)],
        [(72843/1000000), (-112287/200000), (138297/500000), (-138297/500000), (-72843/1000000), (138297/500000), (138297/500000), (-112287/200000)]
      ],
      [
        [(-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000), (3943/1000000), (5393/1000000), (5393/1000000), (2577/100000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000), (5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000)],
        [(3943/1000000), (-2577/100000), (-5393/1000000), (5393/1000000), (-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000), (-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000)],
        [(2577/100000), (1419/6250), (-97863/1000000), (97863/1000000), (-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250)]
      ],
      [
        [(-98/15625), (48439/1000000), (-863/125000), (863/125000), (98/15625), (-863/125000), (-863/125000), (48439/1000000)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(863/125000), (-932/15625), (45601/1000000), (-45601/1000000), (-863/125000), (45601/1000000), (45601/1000000), (-932/15625)],
        [(98/15625), (-48439/1000000), (863/125000), (-863/125000), (-98/15625), (863/125000), (863/125000), (-48439/1000000)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(-863/125000), (932/15625), (-45601/1000000), (45601/1000000), (863/125000), (-45601/1000000), (-45601/1000000), (932/15625)],
        [(48439/1000000), (-11751/100000), (932/15625), (-932/15625), (-48439/1000000), (932/15625), (932/15625), (-11751/100000)]
      ],
      [
        [(-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000), (1241/250000), (1451/1000000), (1451/1000000), (30411/1000000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000), (1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000)],
        [(1241/250000), (-30411/1000000), (-1451/1000000), (1451/1000000), (-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000), (-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000)],
        [(30411/1000000), (18111/250000), (-29149/500000), (29149/500000), (-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000)]
      ]
    ],
    [
      [
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000), (8809/500000), (-8809/500000), (-20653/500000), (-5487/62500), (-20653/500000)],
        [(4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000), (4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000)],
        [(3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000), (3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (-8809/500000), (20653/500000), (-5487/62500), (-20653/500000), (-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (-7391/1000000), (-21171/1000000), (-1803/40000), (-21171/1000000)],
        [(3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000)],
        [(19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (-7391/1000000), (21171/1000000), (-1803/40000), (-21171/1000000), (-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (3223/1000000), (9099/1000000), (19337/1000000), (9099/1000000)],
        [(-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000)],
        [(-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000), (541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (3223/1000000), (-9099/1000000), (19337/1000000), (9099/1000000), (3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000), (303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000), (19/20000), (-19/20000), (-2707/1000000), (-359/62500), (-2707/1000000)],
        [(7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000), (7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000)],
        [(79/500000), (79/500000), (-7/15625), (19/20000), (7/15625), (79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625), (-79/500000), (79/500000), (7/15625), (19/20000), (7/15625)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (-19/20000), (2707/1000000), (-359/62500), (-2707/1000000), (-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000), (-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000), (-1/4000), (1/4000), (361/500000), (1529/1000000), (361/500000)],
        [(-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000), (-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000)],
        [(-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000), (-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000)],
        [(41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000), (41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (1/4000), (-361/500000), (1529/1000000), (361/500000), (1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000), (59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000), (63/1000000), (-63/1000000), (-37/200000), (-39/100000), (-37/200000)],
        [(3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000), (3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000)],
        [(1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000), (1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000), (-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (-63/1000000), (37/200000), (-39/100000), (-37/200000), (-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000)],
        [(-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000), (-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000), (-1/62500), (1/62500), (23/500000), (49/500000), (23/500000)],
        [(-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000), (-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000)],
        [(-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000), (3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (1/62500), (-23/500000), (49/500000), (23/500000), (1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000), (7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(1/250000), (1/250000), (-3/250000), (3/125000), (3/250000), (1/250000), (-1/250000), (-3/250000), (-3/125000), (-3/250000)],
        [(1/500000), (1/500000), (-3/500000), (3/250000), (3/500000), (1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000)],
        [(1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000), (1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000), (-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)],
        [(-1/250000), (-1/250000), (3/250000), (-3/125000), (-3/250000), (-1/250000), (1/250000), (3/250000), (3/125000), (3/250000)],
        [(-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000), (-1/500000), (1/500000), (3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(3493/1000000), (-3493/1000000), (-4141/500000), (-8809/500000), (-4141/500000), (-3493/1000000), (-3493/1000000), (4141/500000), (-8809/500000), (-4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(-3493/1000000), (3493/1000000), (4141/500000), (8809/500000), (4141/500000), (3493/1000000), (3493/1000000), (-4141/500000), (8809/500000), (4141/500000)],
        [(4141/500000), (-4141/500000), (-4859/250000), (-20653/500000), (-4859/250000), (-4141/500000), (-4141/500000), (4859/250000), (-20653/500000), (-4859/250000)],
        [(-8809/500000), (8809/500000), (20653/500000), (5487/62500), (20653/500000), (8809/500000), (8809/500000), (-20653/500000), (5487/62500), (20653/500000)],
        [(-4141/500000), (4141/500000), (4859/250000), (20653/500000), (4859/250000), (4141/500000), (4141/500000), (-4859/250000), (20653/500000), (4859/250000)]
      ],
      [
        [(19/15625), (-19/15625), (-3469/1000000), (-7391/1000000), (-3469/1000000), (-19/15625), (-19/15625), (3469/1000000), (-7391/1000000), (-3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(-19/15625), (19/15625), (3469/1000000), (7391/1000000), (3469/1000000), (19/15625), (19/15625), (-3469/1000000), (7391/1000000), (3469/1000000)],
        [(3469/1000000), (-3469/1000000), (-1243/125000), (-21171/1000000), (-1243/125000), (-3469/1000000), (-3469/1000000), (1243/125000), (-21171/1000000), (-1243/125000)],
        [(-7391/1000000), (7391/1000000), (21171/1000000), (1803/40000), (21171/1000000), (7391/1000000), (7391/1000000), (-21171/1000000), (1803/40000), (21171/1000000)],
        [(-3469/1000000), (3469/1000000), (1243/125000), (21171/1000000), (1243/125000), (3469/1000000), (3469/1000000), (-1243/125000), (21171/1000000), (1243/125000)]
      ],
      [
        [(-541/1000000), (541/1000000), (303/200000), (3223/1000000), (303/200000), (541/1000000), (541/1000000), (-303/200000), (3223/1000000), (303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(541/1000000), (-541/1000000), (-303/200000), (-3223/1000000), (-303/200000), (-541/1000000), (-541/1000000), (303/200000), (-3223/1000000), (-303/200000)],
        [(-303/200000), (303/200000), (2141/500000), (9099/1000000), (2141/500000), (303/200000), (303/200000), (-2141/500000), (9099/1000000), (2141/500000)],
        [(3223/1000000), (-3223/1000000), (-9099/1000000), (-19337/1000000), (-9099/1000000), (-3223/1000000), (-3223/1000000), (9099/1000000), (-19337/1000000), (-9099/1000000)],
        [(303/200000), (-303/200000), (-2141/500000), (-9099/1000000), (-2141/500000), (-303/200000), (-303/200000), (2141/500000), (-9099/1000000), (-2141/500000)]
      ],
      [
        [(79/500000), (-79/500000), (-7/15625), (-19/20000), (-7/15625), (-79/500000), (-79/500000), (7/15625), (-19/20000), (-7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(-79/500000), (79/500000), (7/15625), (19/20000), (7/15625), (79/500000), (79/500000), (-7/15625), (19/20000), (7/15625)],
        [(7/15625), (-7/15625), (-319/250000), (-2707/1000000), (-319/250000), (-7/15625), (-7/15625), (319/250000), (-2707/1000000), (-319/250000)],
        [(-19/20000), (19/20000), (2707/1000000), (359/62500), (2707/1000000), (19/20000), (19/20000), (-2707/1000000), (359/62500), (2707/1000000)],
        [(-7/15625), (7/15625), (319/250000), (2707/1000000), (319/250000), (7/15625), (7/15625), (-319/250000), (2707/1000000), (319/250000)]
      ],
      [
        [(-41/1000000), (41/1000000), (59/500000), (1/4000), (59/500000), (41/1000000), (41/1000000), (-59/500000), (1/4000), (59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(41/1000000), (-41/1000000), (-59/500000), (-1/4000), (-59/500000), (-41/1000000), (-41/1000000), (59/500000), (-1/4000), (-59/500000)],
        [(-59/500000), (59/500000), (341/1000000), (361/500000), (341/1000000), (59/500000), (59/500000), (-341/1000000), (361/500000), (341/1000000)],
        [(1/4000), (-1/4000), (-361/500000), (-1529/1000000), (-361/500000), (-1/4000), (-1/4000), (361/500000), (-1529/1000000), (-361/500000)],
        [(59/500000), (-59/500000), (-341/1000000), (-361/500000), (-341/1000000), (-59/500000), (-59/500000), (341/1000000), (-361/500000), (-341/1000000)]
      ],
      [
        [(1/100000), (-1/100000), (-3/100000), (-63/1000000), (-3/100000), (-1/100000), (-1/100000), (3/100000), (-63/1000000), (-3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(-1/100000), (1/100000), (3/100000), (63/1000000), (3/100000), (1/100000), (1/100000), (-3/100000), (63/1000000), (3/100000)],
        [(3/100000), (-3/100000), (-87/1000000), (-37/200000), (-87/1000000), (-3/100000), (-3/100000), (87/1000000), (-37/200000), (-87/1000000)],
        [(-63/1000000), (63/1000000), (37/200000), (39/100000), (37/200000), (63/1000000), (63/1000000), (-37/200000), (39/100000), (37/200000)],
        [(-3/100000), (3/100000), (87/1000000), (37/200000), (87/1000000), (3/100000), (3/100000), (-87/1000000), (37/200000), (87/1000000)]
      ],
      [
        [(-3/1000000), (3/1000000), (7/1000000), (1/62500), (7/1000000), (3/1000000), (3/1000000), (-7/1000000), (1/62500), (7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(3/1000000), (-3/1000000), (-7/1000000), (-1/62500), (-7/1000000), (-3/1000000), (-3/1000000), (7/1000000), (-1/62500), (-7/1000000)],
        [(-7/1000000), (7/1000000), (11/500000), (23/500000), (11/500000), (7/1000000), (7/1000000), (-11/500000), (23/500000), (11/500000)],
        [(1/62500), (-1/62500), (-23/500000), (-49/500000), (-23/500000), (-1/62500), (-1/62500), (23/500000), (-49/500000), (-23/500000)],
        [(7/1000000), (-7/1000000), (-11/500000), (-23/500000), (-11/500000), (-7/1000000), (-7/1000000), (11/500000), (-23/500000), (-11/500000)]
      ],
      [
        [(1/1000000), (-1/1000000), (-1/500000), (-1/250000), (-1/500000), (-1/1000000), (-1/1000000), (1/500000), (-1/250000), (-1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(-1/1000000), (1/1000000), (1/500000), (1/250000), (1/500000), (1/1000000), (1/1000000), (-1/500000), (1/250000), (1/500000)],
        [(1/500000), (-1/500000), (-3/500000), (-3/250000), (-3/500000), (-1/500000), (-1/500000), (3/500000), (-3/250000), (-3/500000)],
        [(-1/250000), (1/250000), (3/250000), (3/125000), (3/250000), (1/250000), (1/250000), (-3/250000), (3/125000), (3/250000)],
        [(-1/500000), (1/500000), (3/500000), (3/250000), (3/500000), (1/500000), (1/500000), (-3/500000), (3/250000), (3/500000)]
      ]
    ],
    [
      [
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)],
        [(-27071/250000), (-25911/1000000), (-25911/1000000), (134731/500000), (-27071/250000), (-134731/500000), (25911/1000000), (-25911/1000000)],
        [(-25061/1000000), (22527/200000), (22527/200000), (-27071/250000), (-25061/1000000), (27071/250000), (-22527/200000), (22527/200000)],
        [(27071/250000), (25911/1000000), (25911/1000000), (-134731/500000), (27071/250000), (134731/500000), (-25911/1000000), (25911/1000000)],
        [(-22527/200000), (9411/1000000), (9411/1000000), (25911/1000000), (-22527/200000), (-25911/1000000), (-9411/1000000), (9411/1000000)],
        [(22527/200000), (-9411/1000000), (-9411/1000000), (-25911/1000000), (22527/200000), (25911/1000000), (9411/1000000), (-9411/1000000)]
      ],
      [
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)],
        [(214281/1000000), (-48017/200000), (-48017/200000), (486087/1000000), (214281/1000000), (-486087/1000000), (48017/200000), (-48017/200000)],
        [(59509/1000000), (-4213/62500), (-4213/62500), (214281/1000000), (59509/1000000), (-214281/1000000), (4213/62500), (-4213/62500)],
        [(-214281/1000000), (48017/200000), (48017/200000), (-486087/1000000), (-214281/1000000), (486087/1000000), (-48017/200000), (48017/200000)],
        [(4213/62500), (-26939/200000), (-26939/200000), (48017/200000), (4213/62500), (-48017/200000), (26939/200000), (-26939/200000)],
        [(-4213/62500), (26939/200000), (26939/200000), (-48017/200000), (-4213/62500), (48017/200000), (-26939/200000), (26939/200000)]
      ],
      [
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)],
        [(33713/1000000), (58747/125000), (58747/125000), (-431311/500000), (33713/1000000), (431311/500000), (-58747/125000), (58747/125000)],
        [(26619/1000000), (-5047/500000), (-5047/500000), (33713/1000000), (26619/1000000), (-33713/1000000), (5047/500000), (-5047/500000)],
        [(-33713/1000000), (-58747/125000), (-58747/125000), (431311/500000), (-33713/1000000), (-431311/500000), (58747/125000), (-58747/125000)],
        [(5047/500000), (246317/1000000), (246317/1000000), (-58747/125000), (5047/500000), (58747/125000), (-246317/1000000), (246317/1000000)],
        [(-5047/500000), (-246317/1000000), (-246317/1000000), (58747/125000), (-5047/500000), (-58747/125000), (246317/1000000), (-246317/1000000)]
      ],
      [
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)],
        [(59857/1000000), (-79573/200000), (-79573/200000), (792249/1000000), (59857/1000000), (-792249/1000000), (79573/200000), (-79573/200000)],
        [(12507/1000000), (-44533/1000000), (-44533/1000000), (59857/1000000), (12507/1000000), (-59857/1000000), (44533/1000000), (-44533/1000000)],
        [(-59857/1000000), (79573/200000), (79573/200000), (-792249/1000000), (-59857/1000000), (792249/1000000), (-79573/200000), (79573/200000)],
        [(44533/1000000), (-205049/1000000), (-205049/1000000), (79573/200000), (44533/1000000), (-79573/200000), (205049/1000000), (-205049/1000000)],
        [(-44533/1000000), (205049/1000000), (205049/1000000), (-79573/200000), (-44533/1000000), (79573/200000), (-205049/1000000), (205049/1000000)]
      ],
      [
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)],
        [(-72843/1000000), (138297/500000), (138297/500000), (-112287/200000), (-72843/1000000), (112287/200000), (-138297/500000), (138297/500000)],
        [(-1167/250000), (16459/1000000), (16459/1000000), (-72843/1000000), (-1167/250000), (72843/1000000), (-16459/1000000), (16459/1000000)],
        [(72843/1000000), (-138297/500000), (-138297/500000), (112287/200000), (72843/1000000), (-112287/200000), (138297/500000), (-138297/500000)],
        [(-16459/1000000), (130493/1000000), (130493/1000000), (-138297/500000), (-16459/1000000), (138297/500000), (-130493/1000000), (130493/1000000)],
        [(16459/1000000), (-130493/1000000), (-130493/1000000), (138297/500000), (16459/1000000), (-138297/500000), (130493/1000000), (-130493/1000000)]
      ],
      [
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)],
        [(-2577/100000), (-97863/1000000), (-97863/1000000), (1419/6250), (-2577/100000), (-1419/6250), (97863/1000000), (-97863/1000000)],
        [(-3943/1000000), (-5393/1000000), (-5393/1000000), (-2577/100000), (-3943/1000000), (2577/100000), (5393/1000000), (-5393/1000000)],
        [(2577/100000), (97863/1000000), (97863/1000000), (-1419/6250), (2577/100000), (1419/6250), (-97863/1000000), (97863/1000000)],
        [(5393/1000000), (-5019/125000), (-5019/125000), (97863/1000000), (5393/1000000), (-97863/1000000), (5019/125000), (-5019/125000)],
        [(-5393/1000000), (5019/125000), (5019/125000), (-97863/1000000), (-5393/1000000), (97863/1000000), (-5019/125000), (5019/125000)]
      ],
      [
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)],
        [(-48439/1000000), (932/15625), (932/15625), (-11751/100000), (-48439/1000000), (11751/100000), (-932/15625), (932/15625)],
        [(-98/15625), (863/125000), (863/125000), (-48439/1000000), (-98/15625), (48439/1000000), (-863/125000), (863/125000)],
        [(48439/1000000), (-932/15625), (-932/15625), (11751/100000), (48439/1000000), (-11751/100000), (932/15625), (-932/15625)],
        [(-863/125000), (45601/1000000), (45601/1000000), (-932/15625), (-863/125000), (932/15625), (-45601/1000000), (45601/1000000)],
        [(863/125000), (-45601/1000000), (-45601/1000000), (932/15625), (863/125000), (-932/15625), (45601/1000000), (-45601/1000000)]
      ],
      [
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)],
        [(-30411/1000000), (-29149/500000), (-29149/500000), (18111/250000), (-30411/1000000), (-18111/250000), (29149/500000), (-29149/500000)],
        [(-1241/250000), (-1451/1000000), (-1451/1000000), (-30411/1000000), (-1241/250000), (30411/1000000), (1451/1000000), (-1451/1000000)],
        [(30411/1000000), (29149/500000), (29149/500000), (-18111/250000), (30411/1000000), (18111/250000), (-29149/500000), (29149/500000)],
        [(1451/1000000), (-5313/1000000), (-5313/1000000), (29149/500000), (1451/1000000), (-29149/500000), (5313/1000000), (-5313/1000000)],
        [(-1451/1000000), (5313/1000000), (5313/1000000), (-29149/500000), (-1451/1000000), (29149/500000), (-5313/1000000), (5313/1000000)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ],
      [
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)],
        [(0), (0), (0), (0)]
      ]
    ],
    [
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ],
      [
        [(0), (0)],
        [(0), (0)]
      ]
    ]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    ∀ h : ℝ, 0 < h → h < 1 → ∀ x : Fin (24 + 24) → ℝ,
      0 ≤ ∑ i : Fin (24 + 24), x i * ((H h).mulVec x) i := h0_quad_psd
end CPhysUnit557PhysicalResidualPSD275
