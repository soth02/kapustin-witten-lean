import Input3HorizontalPath
open KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3HorizontalPath
set_option autoImplicit false
noncomputable section
namespace Input3MovingGeometry

theorem lift (p p' : Point) : ∃ b : Point, b 3=p' 3 ∧ dist b p≤rT p p' ∧
    ∀ (ζ : ℝ → ℝ) (i : Fin 5) (q : Point), far ζ i b q=far ζ i p' q := by
  let k := fun j : Fin 3 => -toIocDiv (by norm_num : (0:ℝ)<6) (-3) (p' j.castSucc-p j.castSucc)
  let shift : Point := (k 0) • Pi.single (0:Fin 4) (6:ℝ)+(k 1) • Pi.single (1:Fin 4) 6+(k 2) • Pi.single (2:Fin 4) 6
  let b := p'+shift
  have hb : b 3=p' 3 := by simp (config := {decide:=true}) [b,shift,Pi.single_apply]
  refine ⟨b,hb,?_,?_⟩
  · rw [radius_symm p p']
    apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro u
    refine Fin.lastCases ?_ (fun j => ?_) u
    · change dist (b 3) (p 3)≤_;rw [hb,Real.dist_eq];exact (radius_coords p' p).2
    · have h := toIocMod_add_toIocDiv_zsmul (by norm_num : (0:ℝ)<6) (-3) (p' j.castSucc-p j.castSucc)
      change wrap (p' j.castSucc-p j.castSucc)+_= _ at h
      rw [zsmul_eq_mul] at h
      have e : shift j.castSucc=(k j:ℝ)*6 := by fin_cases j <;> simp (config := {decide:=true}) [shift,Pi.single_apply,zsmul_eq_mul]
      have hh : b j.castSucc-p j.castSucc=wrap (p' j.castSucc-p j.castSucc) := by
        change p' j.castSucc+shift j.castSucc-p j.castSucc=_
        rw [e];dsimp only [k];push_cast;linarith
      rw [Real.dist_eq,hh];exact (radius_coords p' p).1 j
  · intro ζ i q
    have per (j : Fin 3) : Function.Periodic (fun x => far ζ i x q) (Pi.single j.castSucc (6:ℝ)) := by
      intro x
      simp only [far,(periodic i x q j).2,(GmLiftGeom268.rT_shift268 (by norm_num) rT (fun _ _ => rfl) x q j).2,
        GmLiftGeom268.height_shift268]
    exact ((((per 0).zsmul (k 0)).add_period ((per 1).zsmul (k 1))).add_period ((per 2).zsmul (k 2))) p'

theorem recover (p b : Point) :
    let a := fun j : Fin 3 => b j.castSucc-p j.castSucc
    let x₁ := step p 0 (a 0) 1
    let x₂ := step x₁ 1 (a 1) 1
    let x₃ := step x₂ 2 (a 2) 1
    x₃=Function.update b 3 (p 3) := by
  dsimp only
  ext u
  fin_cases u <;> simp (config := {decide:=true}) [step,Pi.single_apply,Function.update]

theorem height_vert (p b : Point) :
    rT (Function.update b 3 (p 3)) b=|p 3-b 3| := by
  have e (j : Fin 3) : (Function.update b 3 (p 3)) j.castSucc=b j.castSucc :=
    Function.update_of_ne (Fin.castSucc_ne_last j) _ _
  simp only [rT,e,sub_self,Function.update_self]
  have hz : toIocMod (by norm_num : (0:ℝ)<6) (-3) 0=0 := (toIocMod_eq_self _).mpr ⟨by norm_num,by norm_num⟩
  rw [hz];simp [Real.sqrt_sq_eq_abs]

end Input3MovingGeometry
