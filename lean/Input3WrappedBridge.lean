import Input3ChartActionBounds

open KWTargetPerturbation Input3PhysicalKernel Set
set_option autoImplicit false
noncomputable section
namespace Input3Shell

def wrap (a : ℝ) := toIocMod (by norm_num : (0:ℝ)<6) (-3) a

/-- Two representatives of one circle point can simultaneously be chosen
close to the two given representatives in the ordinary interval. -/
theorem circle_bridge (a b : ℝ) (ha : |a| ≤ 3) (hb : |b| ≤ 3) :
    ∃ (c d : ℝ) (k : ℤ), |c| ≤ 3 ∧ |d| ≤ 3 ∧ c = d+(k:ℝ)*6 ∧
      |a-c| ≤ |wrap (a-b)| ∧ |d-b| ≤ |wrap (a-b)| := by
  obtain ⟨ha1,ha2⟩ := abs_le.mp ha
  obtain ⟨hb1,hb2⟩ := abs_le.mp hb
  by_cases hi : 3 < a-b
  · have hw : wrap (a-b) = a-b-6 := by
      apply (toIocMod_eq_iff ..).mpr
      exact ⟨⟨by linarith,by linarith⟩,1,by simp⟩
    refine ⟨3,-3,1,by norm_num,by norm_num,by norm_num,?_,?_⟩
    · rw [hw,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
    · rw [hw,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
  · by_cases lo : a-b ≤ -3
    · have hw : wrap (a-b) = a-b+6 := by
        apply (toIocMod_eq_iff ..).mpr
        exact ⟨⟨by linarith,by linarith⟩,-1,by simp⟩
      refine ⟨-3,3,-1,by norm_num,by norm_num,by norm_num,?_,?_⟩
      · rw [hw,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
      · rw [hw,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
    · have hw : wrap (a-b) = a-b := (toIocMod_eq_self _).mpr ⟨by linarith,by linarith⟩
      exact ⟨a,a,0,ha,ha,by simp,by simpa only [sub_self,abs_zero] using abs_nonneg (wrap (a-b)),hw.symm ▸ le_rfl⟩

theorem period_lattice {H : Point → KWFmu370.St} (hP : KWGraph545.PeriodicInterior 0 H)
    (x : Fin 3 → ℝ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) 4) (k : Fin 3 → ℤ) :
    H (pt (fun j => x j+(k j:ℝ)*6) y) = H (pt x y) := by
  let f := fun z : Fin 3 → ℝ => H (pt z y)
  have per (j : Fin 3) : Function.Periodic f (Pi.single j (6:ℝ)) := by
    intro z
    have e : pt (z+Pi.single j (6:ℝ)) y = pt z y+Pi.single j.castSucc (6:ℝ) := by
      funext i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · change pt _ y 3 = pt _ y 3 + (Pi.single j.castSucc (6:ℝ) : Point) 3
        have hj : (3:Fin 4) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
        rw [pt_height,pt_height,Pi.single_eq_of_ne hj,add_zero]
      · by_cases hl : l=j
        · subst l; simp [pt,Fin.snoc_castSucc]
        · simp [pt,Fin.snoc_castSucc,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne (Fin.castSucc_injective _ |>.ne hl)]
    change H (pt (z+Pi.single j 6) y) = H (pt z y)
    rw [e]
    simpa only [show 2*KWMW268.a 0 = 6 by norm_num [KWMW268.a]] using hP (pt z y) (show pt z y ∈ KWMW272.Slab by simpa only [KWMW272.Slab,Set.mem_setOf_eq,pt_height] using hy) j
  have hp := (((per 0).zsmul (k 0)).add_period ((per 1).zsmul (k 1))).add_period ((per 2).zsmul (k 2))
  have eq : x + ((k 0) • Pi.single (0:Fin 3) (6:ℝ) + (k 1) • Pi.single (1:Fin 3) 6 + (k 2) • Pi.single (2:Fin 3) 6) =
      (fun j => x j+(k j:ℝ)*6) := by
    funext j
    fin_cases j <;> simp (config := {decide := true}) [Pi.single_apply,zsmul_eq_mul]
  exact eq ▸ hp x

end Input3Shell
