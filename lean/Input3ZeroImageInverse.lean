import Input3ZeroProjectedODE

open MeasureTheory Filter Set GmOffDiagSym159 Input3PhysicalMass Input3SeparatedKernel
open scoped Topology Interval Matrix
set_option autoImplicit false
noncomputable section
namespace Input3ZeroProfile

/-- The selected zero mode of the corrected kernel acts as a left inverse on
bounded physical image profiles with the original positive upper trace. -/
theorem value (U G : ℝ → V) (hG : Measurable G)
    (hGB : ∃ M : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖G s‖ ≤ M)
    (hUB : ∃ M : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖U s‖ ≤ M)
    (hd : ∀ s ∈ Ioo (0:ℝ) 4, HasDerivAt U ((s:ℂ)⁻¹ • (G s + Ac *ᵥ U s)) s)
    (h4 : ∀ a : ℕ, a=1 ∨ a=2 → ∀ k : Fin 24, Tendsto (fun s => row (Ec a) k (U s)) (𝓝[<] 4) (𝓝 0))
    {y : ℝ} (hy : 0<y) (hy4 : y<4) (k : Fin 24) :
    let f := fun s : ℝ => (s⁻¹:ℝ) • ((coeff 0 y s 0) *ᵥ G s) k
    IntervalIntegrable f volume 0 4 ∧ (∫ s in (0:ℝ)..4, f s) = U y k := by
  obtain ⟨M,hM⟩ := hGB
  obtain ⟨N,hN⟩ := hUB
  let l (a : ℕ) (s : ℝ) := (low y s a : ℂ) * row (Ec (-(a:ℤ))) k (G s)
  let h (a : ℕ) (s : ℝ) := (high y s a : ℂ) * row (Ec a) k (G s)
  have il (a : ℕ) (ha : a=1 ∨ a=2) : IntervalIntegrable (l a) volume 0 y := by
    apply weight_integrable hy.le le_rfl hy4.le _ (by unfold low; fun_prop) hG hM
    rcases ha with rfl|rfl
    · exact (lower hy).1
    · exact (lower hy).2.1
  have ih (a : ℕ) (ha : a=1 ∨ a=2) : IntervalIntegrable (h a) volume y 4 := by
    apply weight_integrable hy4.le hy.le le_rfl _ (by unfold high; fun_prop) hG hM
    rcases ha with rfl|rfl
    · exact (upper hy hy4).1
    · exact (upper hy hy4).2.1
  have el (a : ℕ) (ha : a=1 ∨ a=2) : (∫ s in (0:ℝ)..y, l a s) = row (Ec (-(a:ℤ))) k (U y) := by
    apply negative ha hy hy4 _ _ _ _ (il a ha)
    · intro s hs
      simpa only [sub_eq_add_neg,neg_mul] using projected_deriv (hd s hs) (right_eigen a ha).2 k
    · exact ⟨‖row (Ec (-(a:ℤ))) k‖*N,fun s hs => ((row _ k).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hN s hs) (norm_nonneg _))⟩
  have eh (a : ℕ) (ha : a=1 ∨ a=2) : -(∫ s in y..4, h a s) = row (Ec a) k (U y) := by
    apply positive ha hy hy4 _ _ _ (h4 a ha k) (ih a ha)
    exact fun s hs => projected_deriv (hd s hs) (right_eigen a ha).1 k
  let f := fun s : ℝ => (s⁻¹:ℝ) • ((coeff 0 y s 0) *ᵥ G s) k
  have ef (s : ℝ) : f s = (density y s *ᵥ G s) k := by simp [f,density,Matrix.smul_mulVec_assoc]
  have lo : f =ᵐ[volume.restrict (Ι 0 y)] (fun s => l 1 s + l 2 s) := by
    rw [uIoc_of_le hy.le]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=y))] with s hs
    rw [ef,plus hs.2]
    simp [l,row_apply,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Complex.real_smul]
  have up : f =ᵐ[volume.restrict (Ι y 4)] (fun s => -(h 1 s + h 2 s)) := by
    rw [uIoc_of_le hy4.le]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=y) (b:=4))] with s hs
    rw [ef,minus hs.1]
    simp [h,row_apply,Matrix.neg_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Complex.real_smul]
  have i1 := (il 1 (Or.inl rfl))
  have i2 := (il 2 (Or.inr rfl))
  have j1 := (ih 1 (Or.inl rfl))
  have j2 := (ih 2 (Or.inr rfl))
  have I := (i1.add i2).congr lo.symm
  have J := (j1.add j2).neg.congr up.symm
  refine ⟨I.trans J,?_⟩
  change (∫ s in (0:ℝ)..4, f s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals I J,
    intervalIntegral.integral_congr_ae_restrict lo,intervalIntegral.integral_congr_ae_restrict up,
    intervalIntegral.integral_add i1 i2,intervalIntegral.integral_neg,intervalIntegral.integral_add j1 j2,
    neg_add,el 1 (Or.inl rfl),el 2 (Or.inr rfl),eh 1 (Or.inl rfl),eh 2 (Or.inr rfl)]
  have e := congrArg (fun P : M24 => (P *ᵥ U y) k) Ec_sum
  simp only [Matrix.add_mulVec,Pi.add_apply,Matrix.one_mulVec] at e
  simp only [row_apply]
  convert e using 1
  abel_nf

end Input3ZeroProfile
