import AnalyticShapes713

set_option autoImplicit false
noncomputable section
namespace KerRealRemovableCRBridge829
open KWSequential713 KWA3StaticSlices

/-- 820 PROOF.md section 10 notation, verbatim: the plane embedding at fixed (r, t). -/
def embed (r : ℝ) (a : ℂ) (t : ℝ) : SpatialPoint := ![r + a.re, a.im, t]
/-- 820 PROOF.md section 10: complex encoding of a PairValue. -/
noncomputable def encode (v : PairValue) : ℂ := (v 0 : ℂ) - Complex.I * (v 1 : ℂ)
/-- 820 PROOF.md section 10: inverse of `encode`. -/
noncomputable def decode (w : ℂ) : PairValue := (WithLp.equiv 2 _).symm ![w.re, -w.im]
/-- 820 PROOF.md section 10: the real-Frechet d-bar operator. -/
def dbar (h : ℂ → ℂ) (a : ℂ) : ℂ :=
  (fderiv ℝ h a 1 + Complex.I * fderiv ℝ h a Complex.I) / 2

/-- 820 L1: inverse identities. -/
theorem encode_decode (w : ℂ) : encode (decode w) = w := by
  apply Complex.ext <;> simp [encode, decode]

theorem decode_encode (v : PairValue) : decode (encode v) = v := by
  apply PiLp.ext
  intro k
  fin_cases k <;> simp [encode, decode]

/-- 820 L1: norm equality (Euclidean PairValue norm, complex modulus). -/
theorem norm_encode (v : PairValue) : ‖encode v‖ = ‖v‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq]
  congr 1
  simp [encode, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- The inherited coordinate-update derivative is evaluation on its coordinate vector. -/
theorem coordDeriv_eq_fderiv (g : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hg : DifferentiableAt ℝ g z) :
    spatialCoordDeriv g z j = fderiv ℝ g z (Pi.single j 1) := by
  have hu : HasFDerivAt (fun s : ℝ => Function.update z j s)
      (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ ℝ))) (z j) :=
    hasFDerivAt_update (𝕜 := ℝ) (E := fun _ : Fin 3 => ℝ) z (i := j) (z j)
  have hg' : HasFDerivAt g (fderiv ℝ g z) (Function.update z j (z j)) := by
    simpa using hg.hasFDerivAt
  have hh : HasFDerivAt (fun s : ℝ => g (Function.update z j s))
      ((fderiv ℝ g z).comp
        (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ ℝ)))) (z j) :=
    hg'.comp (z j) hu
  unfold spatialCoordDeriv
  rw [hh.hasDerivAt.deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply]
  apply congrArg (fderiv ℝ g z)
  ext k
  by_cases h : k = j <;> simp [Pi.single_apply, h]

/-- 820 L1: the coordinate and encoding bridge, literal header of 820 PROOF.md section 10. -/
theorem dbar_encode_embed (f : SpatialPoint → PairValue) (r t : ℝ) (a : ℂ)
    (hf : DifferentiableAt ℝ f (embed r a t)) :
    dbar (fun w => encode (f (embed r w t))) a =
      (((pairDerivative f 0 (embed r a t) 0 + pairDerivative f 1 (embed r a t) 1 : ℝ) : ℂ) +
        Complex.I * ((pairDerivative f 1 (embed r a t) 0 - pairDerivative f 0 (embed r a t) 1 : ℝ) : ℂ)) / 2 := by
  let z := embed r a t
  have hg (k : Fin 2) : DifferentiableAt ℝ (fun q => f q k) z :=
    ((EuclideanSpace.proj k : PairValue →L[ℝ] ℝ).hasFDerivAt.comp z hf.hasFDerivAt).differentiableAt
  have h0 := Complex.ofRealCLM.hasFDerivAt.comp z
    ((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp z hf.hasFDerivAt)
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp z
    ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp z hf.hasFDerivAt)
  have he := h0.sub (h1.const_mul Complex.I)
  let B : ℂ →L[ℝ] SpatialPoint := ContinuousLinearMap.pi
    ![Complex.reCLM, Complex.imCLM, (0 : ℂ →L[ℝ] ℝ)]
  have hb : HasFDerivAt (fun w => embed r w t) B a := by
    apply hasFDerivAt_pi.mpr
    intro j
    fin_cases j
    · simpa [embed, B] using (hasFDerivAt_const (𝕜 := ℝ) r a).add Complex.reCLM.hasFDerivAt
    · simpa [embed, B] using Complex.imCLM.hasFDerivAt (x := a)
    · simpa [embed, B] using (hasFDerivAt_const (𝕜 := ℝ) t a : HasFDerivAt (fun _ : ℂ => t) 0 a)
  have hB0 : B 1 = Pi.single (0 : Fin 3) 1 := by
    ext j
    fin_cases j <;> simp [B, Pi.single_apply]
  have hB1 : B Complex.I = Pi.single (1 : Fin 3) 1 := by
    ext j
    fin_cases j <;> simp [B, Pi.single_apply]
  have hcomp := he.comp a hb
  have hdf := hcomp.fderiv
  have hp (j : Fin 3) (k : Fin 2) :
      pairDerivative f j z k = (fderiv ℝ f z (Pi.single j 1)) k := by
    change spatialCoordDeriv (fun q => f q k) z j = _
    rw [coordDeriv_eq_fderiv _ _ _ (hg k)]
    change (fderiv ℝ ((EuclideanSpace.proj k : PairValue →L[ℝ] ℝ) ∘ f) z) _ = _
    rw [((EuclideanSpace.proj k).hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
    rfl
  change (fderiv ℝ (fun w => encode (f (embed r w t))) a 1 +
    Complex.I * fderiv ℝ (fun w => encode (f (embed r w t))) a Complex.I) / 2 = _
  change fderiv ℝ (fun w => encode (f (embed r w t))) a = _ at hdf
  rw [hdf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, hB0, hB1]
  rw [hp 0 0, hp 1 1, hp 1 0, hp 0 1]
  change (((fderiv ℝ f z (Pi.single 0 1) 0 : ℝ) : ℂ) -
    Complex.I * ((fderiv ℝ f z (Pi.single 0 1) 1 : ℝ) : ℂ) +
    Complex.I * (((fderiv ℝ f z (Pi.single 1 1) 0 : ℝ) : ℂ) -
      Complex.I * ((fderiv ℝ f z (Pi.single 1 1) 1 : ℝ) : ℂ))) / 2 = _
  push_cast
  ring_nf
  simp [Complex.I_sq]; ring

end KerRealRemovableCRBridge829
