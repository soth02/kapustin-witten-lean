import Input3NearActionSuppliers
import Input3ChartShellTransfer

open KWTargetPerturbation Input3PhysicalKernel Input3Shell Set
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

/-- A single representative of the moving endpoint, for the actual period-six matrix and radius. -/
theorem wrapped_endpoint (p p' q : Point) (i : Fin 5) :
    ∃ b : Point, b 3 = p' 3 ∧ dist b p ≤ rT p p' ∧
      physical i b q = physical i p' q ∧ rT b q = rT p' q := by
  let k := fun j : Fin 3 => -toIocDiv (by norm_num : (0:ℝ)<6) (-3) (p' j.castSucc - p j.castSucc)
  let shift : Point := (k 0) • Pi.single (0:Fin 4) (6:ℝ) + (k 1) • Pi.single (1:Fin 4) 6 + (k 2) • Pi.single (2:Fin 4) 6
  let b := p' + shift
  have hb : b 3 = p' 3 := by simp (config := {decide:=true}) [b,shift,Pi.single_apply]
  have horiz (j : Fin 3) : b j.castSucc-p j.castSucc = wrap (p' j.castSucc-p j.castSucc) := by
    have h := toIocMod_add_toIocDiv_zsmul (by norm_num : (0:ℝ)<6) (-3) (p' j.castSucc-p j.castSucc)
    change wrap (p' j.castSucc-p j.castSucc) + _ = _ at h
    rw [zsmul_eq_mul] at h
    have e : shift j.castSucc = (k j : ℝ)*6 := by
      fin_cases j <;> simp (config := {decide:=true}) [shift,Pi.single_apply,zsmul_eq_mul]
    change p' j.castSucc + shift j.castSucc-p j.castSucc = _
    rw [e]
    dsimp [k]; push_cast; linarith
  have hpper (j : Fin 3) : Function.Periodic (fun x => physical i x q) (Pi.single j.castSucc (6:ℝ)) := fun x => (periodic i x q j).2
  have hrper (j : Fin 3) : Function.Periodic (fun x => rT x q) (Pi.single j.castSucc (6:ℝ)) := fun x => (GmLiftGeom268.rT_shift268 (by norm_num) rT (fun _ _ => rfl) x q j).2
  have ep : physical i b q = physical i p' q := ((((hpper 0).zsmul (k 0)).add_period ((hpper 1).zsmul (k 1))).add_period ((hpper 2).zsmul (k 2))) p'
  have er : rT b q = rT p' q := ((((hrper 0).zsmul (k 0)).add_period ((hrper 1).zsmul (k 1))).add_period ((hrper 2).zsmul (k 2))) p'
  refine ⟨b,hb,?_,ep,er⟩
  rw [radius_symm p p']
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change dist (b 3) (p 3) ≤ _
    rw [hb,Real.dist_eq]
    exact (radius_coords p' p).2
  · rw [Real.dist_eq,horiz]
    exact (radius_coords p' p).1 k

/-- The box around the chosen lift stays in the punctured small cone whenever one cutoff acts. -/
theorem path_radii {p p' q z : Point} (hp : p ∈ KWMW272.Slab)
    (hd : 0 < rT p p') (hsmall : rT p p' ≤ (1/1024)*p 3) (hsep : 4*rT p p' ≤ rT p q)
    (hactive : rT p q ≤ p 3/32 ∨ rT p' q ≤ p' 3/32)
    (hz : dist z p ≤ (3/2)*rT p p') :
    rT p q/4 ≤ rT z q ∧ 0 < rT z q ∧ rT z q ≤ z 3/16 ∧
      p 3/2 ≤ z 3 ∧ z 3 ≤ 2*p 3 ∧ rT p q ≤ p 3/16 := by
  have hy := hp.1
  have hy₄ := hp.2
  have ht := radius_triangle p p' q
  have hh := (abs_le.mp (radius_coords p p').2).1
  have hr : rT p q ≤ p 3/30 := by rcases hactive with h|h <;> linarith
  have hzp : rT z p ≤ 3*rT p p' :=
    ((small_radius z p (by linarith)).2).trans (by linarith)
  have hd₃ := dist_le_pi_dist z p 3
  rw [Real.dist_eq] at hd₃
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp (hd₃.trans hz)
  have h₁ := radius_triangle p z q
  rw [radius_symm p z] at h₁
  have h₂ := radius_triangle z p q
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

end Input3NearSlope
