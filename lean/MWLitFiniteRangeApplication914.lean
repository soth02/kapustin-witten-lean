import MWLitPairedProjectionOrthogonality910
import MWLitOriginalXprimeSliceIntegrability910
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators
namespace MWLitFiniteRangeApplication914

/-- The literal accepted907 finite-range predicate on the original `Xprime`. -/
def IsFinX (u : KWXprimeU1.Xprime) : Prop :=
  ∃ R : Finset (Fin 3 → ℤ),
    Set.EqOn (KWHmu396.Tq 0 0 u.val)
      (fun p => ∑ r ∈ R, MWLitSpModeContract784.modeProjFun r
        (KWHmu396.Tq 0 0 u.val) p) (KWMW268.Q0box 0)

/-! ### Sign-orbit representative (first nonzero coordinate positive; `rho 0 = 0`) -/

/-- `n` is its own representative: first nonzero coordinate positive, or `n = 0`. -/
def PosRep (n : Fin 3 → ℤ) : Prop :=
  0 < n 0 ∨ (n 0 = 0 ∧ (0 < n 1 ∨ (n 1 = 0 ∧ 0 ≤ n 2)))

noncomputable instance : DecidablePred PosRep := fun n => by unfold PosRep; infer_instance

/-- The representative of the sign orbit `{n, -n}`. -/
noncomputable def rho (n : Fin 3 → ℤ) : Fin 3 → ℤ := if PosRep n then n else -n

theorem rho_zero : rho 0 = 0 := by
  unfold rho
  rw [if_pos (show PosRep 0 from Or.inr ⟨rfl, Or.inr ⟨rfl, le_refl _⟩⟩)]

theorem rho_pm (n : Fin 3 → ℤ) : rho n = n ∨ rho n = -n := by
  unfold rho
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem rho_neg (n : Fin 3 → ℤ) : rho (-n) = rho n := by
  unfold rho PosRep
  simp only [Pi.neg_apply]
  split_ifs with h1 h2 h2
  · have h0 : n 0 = 0 := by omega
    have h1' : n 1 = 0 := by omega
    have h2' : n 2 = 0 := by omega
    funext i
    fin_cases i
    · simp [h0]
    · simp [h1']
    · simp [h2']
  · rfl
  · exact neg_neg n
  · exfalso
    omega

theorem rho_rho (n : Fin 3 → ℤ) : rho (rho n) = rho n := by
  rcases rho_pm n with h | h
  · rw [h]; exact h
  · rw [h, rho_neg]; exact h

/-- Exactly one representative per sign orbit in `S.image rho`. -/
theorem mem_orbit_iff {S : Finset (Fin 3 → ℤ)} {r : Fin 3 → ℤ} (hr : r ∈ S.image rho)
    (n : Fin 3 → ℤ) : (r = n ∨ r = -n) ↔ r = rho n := by
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hr
  constructor
  · rintro (h | h)
    · rw [← h, rho_rho]
    · calc rho m = rho (rho m) := (rho_rho m).symm
        _ = rho (-n) := by rw [h]
        _ = rho n := rho_neg n
  · intro h
    rw [h]
    exact rho_pm n

/-- Orbit counting: the paired mask sums to one over `S.image rho` for `n ∈ S`. -/
theorem sum_orbit_mask {E : Type*} [AddCommMonoid E] (S : Finset (Fin 3 → ℤ))
    {n : Fin 3 → ℤ} (hn : n ∈ S) (x : E) :
    ∑ r ∈ S.image rho, (if r = n ∨ r = -n then x else 0) = x := by
  rw [Finset.sum_eq_single_of_mem (rho n) (Finset.mem_image_of_mem rho hn)]
  · rw [if_pos (rho_pm n)]
  · intro r hr hne
    rw [if_neg (fun h => hne ((mem_orbit_iff hr n).mp h))]

/-! ### Chart of a finite sum and the sampled cell -/

theorem chart_sum_apply {ι : Type*} (S : Finset ι) (x : ι → KWXprimeU1.Xprime)
    (p : KWTargetPerturbation.Point) :
    KWHmu396.Tq 0 0 (∑ n ∈ S, x n).val p = ∑ n ∈ S, KWHmu396.Tq 0 0 (x n).val p := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, KWXprimeU1.Xprime_zero_val, map_zero]
    rfl
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, KWXprimeU1.Xprime_add_val, map_add, ← ih]
    rfl

/-- Bounded-kernel integrability of an actual `Xprime` summand on the open cell. -/
theorem kernel_slice_integrable (r : Fin 3 → ℤ) (u : KWXprimeU1.Xprime)
    {p : KWTargetPerturbation.Point} (hp : p ∈ KWMW268.Q0box 0) :
    Integrable (fun s : Fin 3 → ℝ =>
      MWLitSpModeContract784.modeKernel r (fun j => p j.castSucc - s j) •
        KWHmu396.Tq 0 0 u.val (MWLitSpModeContract784.cellPoint s (p 3)))
      (volume.restrict (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3))) := by
  have hf : Integrable (fun s : Fin 3 → ℝ =>
      KWHmu396.Tq 0 0 u.val (MWLitSpModeContract784.cellPoint s (p 3)))
      (volume.restrict (Set.pi Set.univ (fun _ : Fin 3 => Set.Ioo (-3 : ℝ) 3))) :=
    MWLitOriginalXprimeSliceIntegrability910.original_xprime_slice_integrable u (p 3) hp.2
  have hcont : Continuous (fun s : Fin 3 → ℝ =>
      MWLitSpModeContract784.modeKernel r (fun j => p j.castSucc - s j)) :=
    (MWLitPairedProjectionOrthogonality910.continuous_modeKernel r).comp
      (continuous_pi (fun j => continuous_const.sub (continuous_apply j)))
  refine (hf.norm.const_mul 2).mono' (hcont.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun s => ?_))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (MWLitPairedProjectionOrthogonality910.abs_modeKernel_le_two r _) (norm_nonneg _)

/-- Finite additivity of the literal projection at `p ∈ Q`, after slice integrability. -/
theorem modeProjFun_chart_sum {ι : Type*} (r : Fin 3 → ℤ) (S : Finset ι)
    (x : ι → KWXprimeU1.Xprime) {p : KWTargetPerturbation.Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    MWLitSpModeContract784.modeProjFun r (KWHmu396.Tq 0 0 (∑ n ∈ S, x n).val) p =
      ∑ n ∈ S, MWLitSpModeContract784.modeProjFun r (KWHmu396.Tq 0 0 (x n).val) p := by
  simp only [MWLitSpModeContract784.modeProjFun]
  simp_rw [chart_sum_apply S x, Finset.smul_sum]
  rw [integral_finset_sum S (fun n _ => kernel_slice_integrable r (x n) hp), Finset.smul_sum]

/-- The literal projection only samples `Q0box 0` at points of `Q0box 0`. -/
theorem modeProjFun_congr (r : Fin 3 → ℤ)
    {h h' : KWTargetPerturbation.Point → KWFmu370.St}
    (hEq : Set.EqOn h h' (KWMW268.Q0box 0)) {p : KWTargetPerturbation.Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    MWLitSpModeContract784.modeProjFun r h p = MWLitSpModeContract784.modeProjFun r h' p := by
  simp only [MWLitSpModeContract784.modeProjFun]
  congr 1
  refine setIntegral_congr_fun
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)) (fun s hs => ?_)
  rw [hEq (MWLitOriginalXprimeSliceIntegrability910.cellPoint_mem_Q0box hs hp.2)]

/-- Paired mask on an actual range element, transported back with `hI2` on `Q` only. -/
theorem modeProjFun_range (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (hI2 : ∀ n u, Set.EqOn (KWHmu396.Tq 0 0 (PiX n u).val)
      (MWLitSpModeContract784.modeProjFun n (KWHmu396.Tq 0 0 u.val))
      (KWMW268.Q0box 0))
    (r n : Fin 3 → ℤ) (u : KWXprimeU1.Xprime) {p : KWTargetPerturbation.Point}
    (hp : p ∈ KWMW268.Q0box 0) :
    MWLitSpModeContract784.modeProjFun r (KWHmu396.Tq 0 0 (PiX n u).val) p =
      if r = n ∨ r = -n then KWHmu396.Tq 0 0 (PiX n u).val p else 0 := by
  rw [modeProjFun_congr r (hI2 n u) hp]
  have horth := MWLitPairedProjectionOrthogonality910.modeProj_orth r n
    (KWHmu396.Tq 0 0 u.val)
    (MWLitOriginalXprimeSliceIntegrability910.original_xprime_slice_integrable u) hp
  rw [horth]
  by_cases hc : r = n ∨ r = -n
  · rw [if_pos hc, if_pos hc]
    exact (hI2 n u hp).symm
  · rw [if_neg hc, if_neg hc]
    rfl

theorem isFinX_of_ranges
    (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (hI2 : ∀ n u, Set.EqOn (KWHmu396.Tq 0 0 (PiX n u).val)
      (MWLitSpModeContract784.modeProjFun n (KWHmu396.Tq 0 0 u.val))
      (KWMW268.Q0box 0))
    (S : Finset (Fin 3 → ℤ)) (w : (Fin 3 → ℤ) → KWXprimeU1.Xprime) :
    IsFinX (∑ n ∈ S, PiX n (w n)) := by
  refine ⟨S.image rho, fun p hp => ?_⟩
  show KWHmu396.Tq 0 0 (∑ n ∈ S, PiX n (w n)).val p =
    ∑ r ∈ S.image rho, MWLitSpModeContract784.modeProjFun r
      (KWHmu396.Tq 0 0 (∑ n ∈ S, PiX n (w n)).val) p
  rw [chart_sum_apply S (fun n => PiX n (w n)) p]
  rw [Finset.sum_congr rfl (fun r _ => modeProjFun_chart_sum r S (fun n => PiX n (w n)) hp)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [Finset.sum_congr rfl (fun r _ => modeProjFun_range PiX hI2 r n (w n) hp)]
  exact (sum_orbit_mask S hn _).symm

end MWLitFiniteRangeApplication914
