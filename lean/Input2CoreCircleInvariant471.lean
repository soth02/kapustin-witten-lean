import Input2CircleRotatedField464

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff

namespace Input2CoreCircleInvariant471

theorem core_circle_invariant
    (rho : ℝ → Sphere3 → Sphere3) (hrhoc : ∀ s : ℝ, Continuous (rho s))
    (hmp : ∀ s : ℝ, MeasurePreserving (rho s)
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
      ((volume : Measure Euc3).toSphere.restrict {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hrho : ∀ (s : ℝ) (n : Sphere3),
      (rho s n : Euc3) 0 = Real.cos s * (n : Euc3) 0 + Real.sin s * (n : Euc3) 1 ∧
      (rho s n : Euc3) 1 = -(Real.sin s * (n : Euc3) 0) + Real.cos s * (n : Euc3) 1 ∧
      (rho s n : Euc3) 2 = (n : Euc3) 2)
    (W : ℝ → CValue →L[ℂ] CValue)
    (U : ℝ → Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) →L[ℂ]
      Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}))
    (hU : ∀ (s : ℝ) (f : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})),
      U s f =ᵐ[(volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}] fun x => W s (f (rho s x)))
    (C : Submodule ℂ (Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})))
    (hC : ∀ x : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
      x ∈ C ↔ ∃ f : Euc3 → CValue,
        (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
          {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}) ∧
        ∃ hi : MemLp (fun n : Sphere3 => f (n : Euc3)) 2
            ((volume : Measure Euc3).toSphere.restrict
              {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}),
          hi.toLp (fun n : Sphere3 => f (n : Euc3)) = x) :
    ∀ (s : ℝ) (u : Lp CValue 2 ((volume : Measure Euc3).toSphere.restrict
        {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})), u ∈ C → U s u ∈ C := by
  intro s u hu
  obtain ⟨f, ⟨hf, hKf⟩, hi, rfl⟩ := (hC u).mp hu
  let g : Euc3 → CValue := fun y => W s (f
    ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (![Real.cos s * y 0 + Real.sin s * y 1,
        -Real.sin s * y 0 + Real.cos s * y 1, y 2] : Fin 3 → ℝ)))
  obtain ⟨hg, hKg, hrep⟩ :=
    Input2CircleRotatedField464.rotated_field_admissible
      (Real.cos s) (Real.sin s) (rho s) (hrhoc s) (hrho s) (W s) f hf hKf g
      (fun _ => rfl)
  let hgi := Input2AngularCoreSubmodule336.smooth_restriction_memLp g hg
  apply (hC _).mpr
  refine ⟨g, ⟨hg, hKg⟩, hgi, ?_⟩
  apply Lp.ext
  have hpull := (hmp s).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp hi)
  filter_upwards [MemLp.coeFn_toLp hgi, hU s (hi.toLp _), hpull] with n hn hUn hfn
  exact hn.trans ((hrep n).trans ((congrArg (W s) hfn).symm.trans hUn.symm))


end Input2CoreCircleInvariant471
