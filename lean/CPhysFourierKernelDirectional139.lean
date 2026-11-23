import CPhysSourceValueSmooth114

set_option autoImplicit false
open scoped Matrix
namespace CPhysFourierKernelDirectional139
theorem kernel_directional_coordinate
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (n : ℤ) (α : ℝ) (x w : KWCPhys363.Cartesian) (k : Fin 24) :
    let R : KWCPhys363.Cartesian → KWCPhys363.Cartesian := fun z =>
      (![Real.cos α * z 0 - Real.sin α * z 1,
        Real.sin α * z 0 + Real.cos α * z 1, z 2] : KWCPhys363.Cartesian)
    let K : KWCPhys363.Cartesian → KWCPhys363.C24 := fun z j =>
      KWCPhys363.phase (-n) α *
        KWCPhys363.mv (KWCPhys363.Uinv α)
          (fun i : Fin 24 => (KWCPhys363.sourceValue v (R z) i : ℂ)) j
    (fderiv ℝ K x w) k =
      KWCPhys363.phase (-n) α *
        KWCPhys363.mv (KWCPhys363.Uinv α)
          (fun i : Fin 24 =>
            ((fderiv ℝ (fun z : KWCPhys363.Cartesian =>
                KWCPhys363.sourceValue v z i) (R x) (R w) : ℝ) : ℂ)) k := by
  let R : KWCPhys363.Cartesian → KWCPhys363.Cartesian := fun z =>
    (![Real.cos α * z 0 - Real.sin α * z 1,
      Real.sin α * z 0 + Real.cos α * z 1, z 2] : KWCPhys363.Cartesian)
  let r : KWCPhys363.Cartesian →L[ℝ] KWCPhys363.Cartesian :=
    ContinuousLinearMap.pi
      (![Real.cos α • ContinuousLinearMap.proj (0 : Fin 3) -
          Real.sin α • ContinuousLinearMap.proj (1 : Fin 3),
        Real.sin α • ContinuousLinearMap.proj (0 : Fin 3) +
          Real.cos α • ContinuousLinearMap.proj (1 : Fin 3),
        ContinuousLinearMap.proj (2 : Fin 3)] :
        Fin 3 → (KWCPhys363.Cartesian →L[ℝ] ℝ))
  have hr (z : KWCPhys363.Cartesian) : r z = R z := by
    ext i
    fin_cases i <;> simp [r, R]
  let s : KWCPhys363.Cartesian → KWCPhys363.C24 :=
    fun z i => (KWCPhys363.sourceValue v z i : ℂ)
  let d : KWCPhys363.Cartesian →L[ℝ] KWCPhys363.C24 :=
    ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp
      (fderiv ℝ (fun z : KWCPhys363.Cartesian => KWCPhys363.sourceValue v z i) (R x))
  have hs : HasFDerivAt s d (R x) := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact Complex.ofRealCLM.hasFDerivAt.comp (R x)
      ((CPhysSourceValueSmooth114.sourceValue_differentiable v hv i) (R x)).hasFDerivAt
  let b : KWCPhys363.C24 →L[ℝ] KWCPhys363.C24 :=
    ContinuousLinearMap.pi fun j =>
      ∑ i : Fin 24, (KWCPhys363.Uinv α j i : ℂ) •
        (ContinuousLinearMap.proj i : KWCPhys363.C24 →L[ℝ] ℂ)
  let f : KWCPhys363.C24 →L[ℝ] KWCPhys363.C24 :=
    KWCPhys363.phase (-n) α • b
  have hf (a : KWCPhys363.C24) (j : Fin 24) :
      f a j = KWCPhys363.phase (-n) α * KWCPhys363.mv (KWCPhys363.Uinv α) a j := by
    simp [f, b, KWCPhys363.mv]
  have hsr : HasFDerivAt (fun z => s (r z)) (d.comp r) x := by
    have hs' : HasFDerivAt s d (r x) := by simpa only [hr] using hs
    exact hs'.comp x r.hasFDerivAt
  have h := f.hasFDerivAt.comp x hsr
  change HasFDerivAt (fun z => f (s (r z))) (f.comp (d.comp r)) x at h
  have heq : (fun z => f (s (r z))) =
      (fun z j => KWCPhys363.phase (-n) α *
        KWCPhys363.mv (KWCPhys363.Uinv α)
          (fun i : Fin 24 => (KWCPhys363.sourceValue v (R z) i : ℂ)) j) := by
    funext z j
    rw [hf, hr]
  rw [heq] at h
  dsimp only
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hf, hr]
  rfl
end CPhysFourierKernelDirectional139
