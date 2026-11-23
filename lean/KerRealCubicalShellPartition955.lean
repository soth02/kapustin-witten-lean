import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace KerRealCubicalShellPartition955
abbrev Z := Fin 3 → ℝ
noncomputable def lo (R eps : ℝ) (t : Fin 3) : ℝ :=
  if t = 0 then -R else if t = 1 then -eps else eps
noncomputable def hi (R eps : ℝ) (t : Fin 3) : ℝ :=
  if t = 0 then -eps else if t = 1 then eps else R
noncomputable def indices : Finset (Fin 3 → Fin 3) :=
  Finset.univ.erase (fun _ => (1 : Fin 3))
noncomputable def cube (s : ℝ) : Set Z :=
  Set.Icc (fun _ => -s) (fun _ => s)
noncomputable def shell (R eps : ℝ) : Set Z := cube R \ cube eps
noncomputable def closedBox (R eps : ℝ) (a : Fin 3 → Fin 3) : Set Z :=
  Set.Icc (fun j => lo R eps (a j)) (fun j => hi R eps (a j))

/-- Open coordinate box with the same ordered endpoints as `closedBox`. -/
noncomputable def openBox (R eps : ℝ) (a : Fin 3 → Fin 3) : Set Z :=
  Set.pi Set.univ (fun j => Set.Ioo (lo R eps (a j)) (hi R eps (a j)))

theorem mem_closedBox_iff (R eps : ℝ) (a : Fin 3 → Fin 3) (q : Z) :
    q ∈ closedBox R eps a ↔ ∀ j, lo R eps (a j) ≤ q j ∧ q j ≤ hi R eps (a j) := by
  simp only [closedBox, Set.mem_Icc, Pi.le_def, ← forall_and]

theorem mem_cube_iff (s : ℝ) (q : Z) : q ∈ cube s ↔ ∀ j, -s ≤ q j ∧ q j ≤ s := by
  simp only [cube, Set.mem_Icc, Pi.le_def, ← forall_and]

theorem mem_openBox_iff (R eps : ℝ) (a : Fin 3 → Fin 3) (q : Z) :
    q ∈ openBox R eps a ↔ ∀ j, lo R eps (a j) < q j ∧ q j < hi R eps (a j) := by
  simp only [openBox, Set.mem_univ_pi, Set.mem_Ioo]

theorem lo_zero (R eps : ℝ) : lo R eps 0 = -R := by simp [lo]
theorem lo_one (R eps : ℝ) : lo R eps 1 = -eps := by simp [lo]
theorem lo_two (R eps : ℝ) : lo R eps 2 = eps := by simp [lo]
theorem hi_zero (R eps : ℝ) : hi R eps 0 = -eps := by simp [hi]
theorem hi_one (R eps : ℝ) : hi R eps 1 = eps := by simp [hi]
theorem hi_two (R eps : ℝ) : hi R eps 2 = R := by simp [hi]

theorem fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  revert t; decide

theorem lo_lt_hi {R eps : ℝ} (heps : 0 < eps) (hepsR : eps < R) (t : Fin 3) :
    lo R eps t < hi R eps t := by
  rcases fin3_cases t with rfl | rfl | rfl <;>
    simp only [lo_zero, lo_one, lo_two, hi_zero, hi_one, hi_two] <;> linarith

theorem neg_le_lo {R eps : ℝ} (heps : 0 < eps) (hepsR : eps < R) (t : Fin 3) :
    -R ≤ lo R eps t := by
  rcases fin3_cases t with rfl | rfl | rfl <;>
    simp only [lo_zero, lo_one, lo_two] <;> linarith

theorem hi_le {R eps : ℝ} (heps : 0 < eps) (hepsR : eps < R) (t : Fin 3) :
    hi R eps t ≤ R := by
  rcases fin3_cases t with rfl | rfl | rfl <;>
    simp only [hi_zero, hi_one, hi_two] <;> linarith

/-- A noncentral open interval avoids the closed inner interval `[-eps, eps]`. -/
theorem not_inner_of_ne_one {R eps : ℝ} {t : Fin 3} (ht : t ≠ 1) {x : ℝ}
    (hx : lo R eps t < x ∧ x < hi R eps t) : ¬(-eps ≤ x ∧ x ≤ eps) := by
  rintro ⟨h1, h2⟩
  rcases fin3_cases t with rfl | rfl | rfl
  · rw [lo_zero, hi_zero] at hx; linarith [hx.2]
  · exact ht rfl
  · rw [lo_two, hi_two] at hx; linarith [hx.1]

/-- A noncentral closed interval does not contain `0`. -/
theorem zero_not_mem_interval {R eps : ℝ} (heps : 0 < eps) {t : Fin 3} (ht : t ≠ 1) :
    ¬(lo R eps t ≤ 0 ∧ 0 ≤ hi R eps t) := by
  rintro ⟨h1, h2⟩
  rcases fin3_cases t with rfl | rfl | rfl
  · rw [hi_zero] at h2; linarith
  · exact ht rfl
  · rw [lo_two] at h1; linarith

theorem hi_le_lo_of_lt {R eps : ℝ} (heps : 0 < eps) {t s : Fin 3} (h : t < s) :
    hi R eps t ≤ lo R eps s := by
  rcases fin3_cases t with rfl | rfl | rfl <;> rcases fin3_cases s with rfl | rfl | rfl <;>
    simp only [lo_zero, lo_one, lo_two, hi_zero, hi_one, hi_two] <;>
    first | linarith | exact absurd h (by decide)

/-- Distinct interval indices have disjoint open intervals. -/
theorem interval_disjoint {R eps : ℝ} (heps : 0 < eps) {t s : Fin 3} (hts : t ≠ s) {x : ℝ}
    (hx : lo R eps t < x ∧ x < hi R eps t) (hy : lo R eps s < x ∧ x < hi R eps s) : False := by
  rcases lt_or_gt_of_ne hts with h | h
  · have := hi_le_lo_of_lt (R := R) heps h; linarith [hx.2, hy.1]
  · have := hi_le_lo_of_lt (R := R) heps h; linarith [hx.1, hy.2]

/-- Every point of `[-R, R]` lies in one of the three ordered closed intervals. -/
theorem coord_cover {R eps x : ℝ} (hx : -R ≤ x ∧ x ≤ R) :
    ∃ t : Fin 3, lo R eps t ≤ x ∧ x ≤ hi R eps t := by
  by_cases h1 : x < -eps
  · exact ⟨0, by rw [lo_zero, hi_zero]; exact ⟨hx.1, h1.le⟩⟩
  · by_cases h2 : x ≤ eps
    · exact ⟨1, by rw [lo_one, hi_one]; exact ⟨not_lt.mp h1, h2⟩⟩
    · exact ⟨2, by rw [lo_two, hi_two]; exact ⟨(not_le.mp h2).le, hx.2⟩⟩

theorem ne_center_of_mem {a : Fin 3 → Fin 3} (ha : a ∈ indices) :
    a ≠ fun _ => (1 : Fin 3) := by
  unfold indices at ha
  exact (Finset.mem_erase.mp ha).1

theorem openBox_subset_shell {R eps : ℝ} (heps : 0 < eps) (hepsR : eps < R)
    {a : Fin 3 → Fin 3} (ha : a ∈ indices) : openBox R eps a ⊆ shell R eps := by
  intro q hq
  rw [mem_openBox_iff] at hq
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_center_of_mem ha)
  show q ∈ cube R ∧ q ∉ cube eps
  refine ⟨(mem_cube_iff R q).mpr fun k => ⟨?_, ?_⟩, fun hin => ?_⟩
  · linarith [(hq k).1, neg_le_lo heps hepsR (a k)]
  · linarith [(hq k).2, hi_le heps hepsR (a k)]
  · exact not_inner_of_ne_one hj (hq j) ((mem_cube_iff eps q).mp hin j)

theorem shell_subset_iUnion (R eps : ℝ) :
    shell R eps ⊆ ⋃ a ∈ indices, closedBox R eps a := by
  intro q hq
  obtain ⟨hR, hin⟩ := hq
  have hRj := (mem_cube_iff R q).mp hR
  choose a ha using fun j => coord_cover (R := R) (eps := eps) (hRj j)
  refine Set.mem_iUnion₂.mpr ⟨a, ?_, (mem_closedBox_iff R eps a q).mpr ha⟩
  unfold indices
  refine Finset.mem_erase.mpr ⟨fun h => hin ((mem_cube_iff eps q).mpr fun j => ?_),
    Finset.mem_univ _⟩
  have hj := ha j
  simp only [h, lo_one, hi_one] at hj
  exact hj

theorem openBox_ae_eq (R eps : ℝ) (a : Fin 3 → Fin 3) :
    openBox R eps a =ᵐ[(volume : Measure Z)] closedBox R eps a := by
  rw [volume_pi]
  exact Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ => volume)
    (f := fun j => lo R eps (a j)) (g := fun j => hi R eps (a j))

theorem openBox_disjoint {R eps : ℝ} (heps : 0 < eps) {a b : Fin 3 → Fin 3} (hab : a ≠ b) :
    Disjoint (openBox R eps a) (openBox R eps b) := by
  rw [Set.disjoint_left]
  intro q hqa hqb
  rw [mem_openBox_iff] at hqa hqb
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
  exact interval_disjoint heps hj (hqa j) (hqb j)

open Filter in
theorem iUnion_openBox_ae_eq (R eps : ℝ) :
    (⋃ a ∈ indices, openBox R eps a) =ᵐ[(volume : Measure Z)]
      ⋃ a ∈ indices, closedBox R eps a :=
  EventuallyEq.countable_iUnion fun a =>
    EventuallyEq.countable_iUnion fun _ => openBox_ae_eq R eps a

theorem indices_card : indices.card = 26 := by
  unfold indices
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]
  norm_num

theorem zero_not_mem_closedBox {R eps : ℝ} (heps : 0 < eps) {a : Fin 3 → Fin 3}
    (ha : a ∈ indices) : (0 : Z) ∉ closedBox R eps a := by
  intro h0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_center_of_mem ha)
  exact zero_not_mem_interval heps hj ((mem_closedBox_iff R eps a 0).mp h0 j)

theorem shell_ae_eq_iUnion {R eps : ℝ} (heps : 0 < eps) (hepsR : eps < R) :
    shell R eps =ᵐ[(volume : Measure Z)] ⋃ a ∈ indices, closedBox R eps a := by
  have hU := iUnion_openBox_ae_eq R eps
  have hsub : (⋃ a ∈ indices, openBox R eps a) ⊆ shell R eps :=
    Set.iUnion₂_subset fun _ ha => openBox_subset_shell heps hepsR ha
  exact (shell_subset_iUnion R eps).eventuallyLE.antisymm
    (hU.symm.le.trans hsub.eventuallyLE)

theorem closedBox_aedisjoint {R eps : ℝ} (heps : 0 < eps) {a b : Fin 3 → Fin 3}
    (hab : a ≠ b) :
    AEDisjoint (volume : Measure Z) (closedBox R eps a) (closedBox R eps b) :=
  (openBox_disjoint heps hab).aedisjoint.congr
    (openBox_ae_eq R eps a).symm (openBox_ae_eq R eps b).symm

theorem integrableOn_closedBox {R eps : ℝ} (heps : 0 < eps) (hepsR : eps < R)
    {f : Z → ℝ} (hf : IntegrableOn f (shell R eps) (volume : Measure Z))
    {a : Fin 3 → Fin 3} (ha : a ∈ indices) :
    IntegrableOn f (closedBox R eps a) (volume : Measure Z) :=
  (hf.mono_set (openBox_subset_shell heps hepsR ha)).congr_set_ae
    (openBox_ae_eq R eps a).symm

theorem integral_shell_eq_sum {R eps : ℝ} (heps : 0 < eps) (hepsR : eps < R)
    {f : Z → ℝ} (hf : IntegrableOn f (shell R eps) (volume : Measure Z)) :
    (∫ q in shell R eps, f q ∂(volume : Measure Z)) =
      ∑ a ∈ indices, ∫ q in closedBox R eps a, f q ∂(volume : Measure Z) := by
  have hopen : shell R eps =ᵐ[(volume : Measure Z)] ⋃ a ∈ indices, openBox R eps a :=
    (shell_ae_eq_iUnion heps hepsR).trans (iUnion_openBox_ae_eq R eps).symm
  have hmeas : ∀ a ∈ indices, MeasurableSet (openBox R eps a) := fun _ _ =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hpair : Set.Pairwise (↑indices) (Function.onFun Disjoint (openBox R eps)) :=
    fun _ _ _ _ hab => openBox_disjoint heps hab
  have hint : ∀ a ∈ indices, IntegrableOn f (openBox R eps a) (volume : Measure Z) :=
    fun _ ha => hf.mono_set (openBox_subset_shell heps hepsR ha)
  rw [setIntegral_congr_set hopen, integral_finset_biUnion indices hmeas hpair hint]
  exact Finset.sum_congr rfl fun a _ => setIntegral_congr_set (openBox_ae_eq R eps a)

theorem cubical_shell_partition (R eps : ℝ) (heps : 0 < eps) (hepsR : eps < R) :
    indices.card = 26 ∧
    (∀ a ∈ indices, (∀ j, lo R eps (a j) < hi R eps (a j)) ∧
      (0 : Z) ∉ closedBox R eps a) ∧
    (shell R eps =ᵐ[(volume : Measure Z)] ⋃ a ∈ indices, closedBox R eps a) ∧
    (∀ a ∈ indices, ∀ b ∈ indices, a ≠ b →
      AEDisjoint (volume : Measure Z) (closedBox R eps a) (closedBox R eps b)) ∧
    (∀ f : Z → ℝ, IntegrableOn f (shell R eps) (volume : Measure Z) →
      (∀ a ∈ indices, IntegrableOn f (closedBox R eps a) (volume : Measure Z)) ∧
      (∫ q in shell R eps, f q ∂(volume : Measure Z)) =
        ∑ a ∈ indices, ∫ q in closedBox R eps a, f q ∂(volume : Measure Z)) := by
  exact ⟨indices_card, fun a ha => ⟨fun j => lo_lt_hi heps hepsR (a j),
    zero_not_mem_closedBox heps ha⟩, shell_ae_eq_iUnion heps hepsR,
    fun _ _ _ _ hab => closedBox_aedisjoint heps hab,
    fun _ hf => ⟨fun _ ha => integrableOn_closedBox heps hepsR hf ha,
      integral_shell_eq_sum heps hepsR hf⟩⟩
end KerRealCubicalShellPartition955
