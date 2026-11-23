import Input3N2Translation
open Set KWTargetPerturbation Input3PhysicalKernel Input3Shell
set_option autoImplicit false
namespace Input3N2

noncomputable def move (j : Fin 3) (t : ℝ) (q : Point) : Point := q + Pi.single j.castSucc t

theorem move_height (j : Fin 3) (t : ℝ) (q : Point) : move j t q 3 = q 3 :=
  GmLiftGeom268.height_shift268 q j t

theorem move_slab (j : Fin 3) (t : ℝ) (q : Point) : move j t q ∈ KWMW272.Slab ↔ q ∈ KWMW272.Slab :=
  GmLiftGeom268.slab_shift268 q j t

theorem move_add (j : Fin 3) (t s : ℝ) (p : Point) : move j s (move j t p) = move j (t+s) p := by
  simp [move,Pi.single_add,add_assoc]

theorem radius_move (j : Fin 3) (t : ℝ) (p q : Point) : rT (move j t p) (move j t q) = rT p q := by
  simp only [rT,move,Pi.add_apply,add_sub_add_right_eq_sub]

theorem physical_move (i : Fin 5) (j : Fin 3) (t : ℝ) (p q : Point) :
    physical i (move j t p) (move j t q) = physical i p q := by
  have hdisp : disp (move j t p) (move j t q) = disp p q := by
    funext k; simp [disp,move]
  have hg : Guard (move j t p) (move j t q) ↔ Guard p q := by
    unfold Guard
    rw [move_slab,move_slab,radius_move]
  by_cases h : Guard p q
  · rw [onGuard i _ _ (hg.mpr h).1 (hg.mpr h).2.1 (hg.mpr h).2.2,onGuard i _ _ h.1 h.2.1 h.2.2,hdisp,move_height,move_height]
  · rw [offGuard _ _ _ (mt hg.mp h),offGuard _ _ _ h]

theorem shifted_period (j : Fin 3) (t : ℝ) (q : Point) :
    ∃ m : ℤ, shift j t q = move j t q + m • Pi.single j.castSucc (6:ℝ) := by
  let v := q j.castSucc+t
  let m := toIocDiv (by norm_num : (0:ℝ)<6) (-3) v
  refine ⟨-m,?_⟩
  funext i
  by_cases hi : i=j.castSucc
  · subst i
    have h := toIocMod_add_toIocDiv_zsmul (by norm_num : (0:ℝ)<6) (-3) v
    change wrap v + m • (6:ℝ) = v at h
    simp only [shift,if_pos rfl,move,Pi.add_apply,Pi.single_eq_same,Pi.smul_apply,neg_smul,Pi.neg_apply,ite_true]
    change wrap v = v + -(m • (6:ℝ))
    linarith
  · simp [shift,move,hi,Pi.single_eq_of_ne hi]

theorem radius_shift (j : Fin 3) (t : ℝ) (p q : Point) : rT p (shift j t q) = rT p (move j t q) := by
  obtain ⟨m,he⟩ := shifted_period j t q
  rw [he]
  have h : Function.Periodic (rT p) (Pi.single j.castSucc (6:ℝ)) := fun x =>
    (GmLiftGeom268.rT_shift268 (by norm_num) rT (fun _ _ => rfl) p x j).1
  exact h.zsmul m _

theorem physical_shift (i : Fin 5) (j : Fin 3) (t : ℝ) (p q : Point) :
    physical i p (shift j t q) = physical i p (move j t q) := by
  obtain ⟨m,he⟩ := shifted_period j t q
  rw [he]
  exact (Function.Periodic.zsmul (show Function.Periodic (physical i p) (Pi.single j.castSucc 6) from fun x => (periodic i p x j).1) m) _

theorem radius_direction (j : Fin 3) (t : ℝ) (p : Point) : rT (move j t p) p ≤ |t| := by
  have hz : wrap 0 = 0 := (toIocMod_eq_self _).mpr (by constructor <;> norm_num)
  have hh (k : Fin 3) : (move j t p) k.castSucc - p k.castSucc = if k=j then t else 0 := by
    simp [move,Pi.single_apply,eq_comm]
  change Real.sqrt ((∑ k : Fin 3, |wrap ((move j t p) k.castSucc - p k.castSucc)|^2) + ((move j t p) 3 - p 3)^2) ≤ _
  simp only [hh,move_height,sub_self,zero_pow (by decide : 2≠0),add_zero]
  simp only [apply_ite (fun v => wrap v),hz,apply_ite abs,abs_zero,ite_pow,zero_pow (by decide : 2≠0),Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simpa only [Real.sqrt_sq (abs_nonneg _)] using wrap_le_abs t

theorem radius_change (j : Fin 3) (t : ℝ) (p q : Point) :
    |rT (move j t p) q-rT p q| ≤ |t| := by
  have h₁ := radius_triangle (move j t p) p q
  have h₂ := radius_triangle p (move j t p) q
  rw [radius_symm p (move j t p)] at h₂
  exact abs_le.mpr ⟨by linarith [radius_direction j t p],by linarith [radius_direction j t p]⟩

end Input3N2
