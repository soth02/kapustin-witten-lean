import Input3PhysicalIdentification
open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalKernel

theorem guard_open : IsOpen {z : Point × Point | Guard z.1 z.2} := by
  have slab : IsOpen KWMW272.Slab := (isOpen_Ioo.preimage (continuous_apply (3 : Fin 4)) :
    IsOpen ((fun p : Point => p 3) ⁻¹' Ioo (0 : ℝ) 4))
  have hd : Continuous (fun z : Point × Point => disp z.1 z.2) :=
    continuous_pi fun j => ((continuous_apply _).comp continuous_fst).sub
      ((continuous_apply _).comp continuous_snd)
  have hh : IsOpen {z : Point × Point | ∃ j, dj j (disp z.1 z.2) ≠ 0} := by
    simp only [setOf_exists]
    exact isOpen_iUnion fun j => isOpen_ne_fun ((GmFourierContinuity249.continuous_dj249 j).comp hd)
      continuous_const
  have hv : IsOpen {z : Point × Point | z.1 3 ≠ z.2 3} :=
    isOpen_ne_fun ((continuous_apply _).comp continuous_fst) ((continuous_apply _).comp continuous_snd)
  have he : {z : Point × Point | Guard z.1 z.2} =
      (KWMW272.Slab ×ˢ KWMW272.Slab) ∩ ({z : Point × Point | ∃ j, dj j (disp z.1 z.2) ≠ 0} ∪
        {z : Point × Point | z.1 3 ≠ z.2 3}) := by
    ext z
    simp only [Set.mem_setOf_eq, Guard, guard_iff, Set.mem_inter_iff, Set.mem_prod, Set.mem_union]
    simp_rw [← GmLiftHR270.hr_dom270, disp]
    tauto
  rw [he]
  exact (slab.prod slab).inter (hh.union hv)

theorem tangential_disp (p q : Point) (j : Fin 3) (t : ℝ) :
    disp (p + Pi.single j.castSucc t) q = disp p q + Pi.single j t := by
  ext a
  by_cases h : a = j
  · subst a
    simp [disp, Pi.single_apply]
    ring
  · simp [disp, Pi.single_apply, h, Ne.symm h]

theorem near_guard (p q : Point) (h : Guard p q) (j : Fin 4) :
    ∀ᶠ t : ℝ in 𝓝 0, Guard (p + Pi.single j t) q := by
  have hp : Continuous (fun t : ℝ => p + Pi.single j t) :=
    continuous_const.add (continuous_pi fun a => by
      by_cases he : a = j
      · subst a; simpa using (continuous_id : Continuous (id : ℝ → ℝ))
      · simpa [Pi.single_apply, he, Ne.symm he] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))))
  have hm := ((hp.prodMk (continuous_const (y := q))).continuousAt (x := 0)).eventually_mem
    (guard_open.mem_nhds (by simpa using h : (p + Pi.single j (0 : ℝ),q) ∈ {z : Point × Point | Guard z.1 z.2}))
  exact hm

end Input3PhysicalKernel
