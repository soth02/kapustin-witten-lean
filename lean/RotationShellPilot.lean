import CoreShellIBP

/-! # Packet 017, parent: Cartesian rotation-generator pairing on the actual core shell

A first-order Cartesian generator `L_a F = Σ_j c_j ∂_j F` with linear coefficients
`c_j(z) = Σ_k a k j * z k` and an **antisymmetric** coefficient table `a` (the rotation
generators `z_p ∂_q − z_q ∂_p` are the instances `rotA p q`).  For smooth compactly supported
`F, ψ` on the physical carrier (full product Lebesgue `volume` on `SpatialPoint = Fin 3 → ℝ`),

    ∫ (L_a F) ψ = − ∫ F (L_a ψ)

follows from the accepted `integral_spatialCoordDeriv_mul` (batch 009) termwise, because the
divergence of the coefficient field is `Σ_j a j j = 0`.  The companion identity
`Σ_j z_j c_j(z) = 0` (antisymmetry) is the algebraic reason a radial cutoff commutes with `L_a`.
The literal consumer instance is the accepted core shell `coreShell v R s` (batch 008), whose
smoothness and compact support are the accepted `coreShell_contDiff`/`coreShell_hasCompactSupport`.

Nothing here is a symmetry statement about the angular operator `B`, about `SymmetricPair J B`,
about any polar/sphere integral, or about the matrix-valued generator `C̃_j = ½ Σ_k z_k [K_k, K_j]`;
the scalar pairing is the pilot for that matrix version and is applied one form slot at a time. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWRotationShell

open MeasureTheory Measure Set Filter Topology Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWRegularityImports
open KWAngularCoreShell KWAngularNullLimit
open scoped ContDiff

/-! ## 1. Linear coefficient fields and the generator -/

/-- Linear coefficient field `c_j(z) = Σ_k a k j * z k`. -/
noncomputable def linCoef (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) (z : SpatialPoint) : ℝ := ∑ k : Fin 3, a k j * z k

/-- The first-order Cartesian generator `L_a F = Σ_j c_j ∂_j F` (literal coordinate derivatives). -/
noncomputable def gen (a : Fin 3 → Fin 3 → ℝ) (F : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, linCoef a j z * spatialCoordDeriv F z j

/-- Antisymmetry of the coefficient table. -/
noncomputable def Antisym (a : Fin 3 → Fin 3 → ℝ) : Prop := ∀ k j : Fin 3, a k j = -(a j k)

theorem Antisym.diag {a : Fin 3 → Fin 3 → ℝ} (ha : Antisym a) (j : Fin 3) : a j j = 0 := by
  have h := ha j j; linarith

/-- The rotation generator in the `(p, q)` coordinate plane: `L = z_p ∂_q − z_q ∂_p`. -/
noncomputable def rotA (p q : Fin 3) : Fin 3 → Fin 3 → ℝ :=
  fun k j => (if k = p ∧ j = q then 1 else 0) - (if k = q ∧ j = p then 1 else 0)

theorem rotA_antisym (p q : Fin 3) : Antisym (rotA p q) := by
  intro k j
  fin_cases p <;> fin_cases q <;> fin_cases k <;> fin_cases j <;> simp [rotA]

/-- The generator is not a zero fixture: the `(0,1)` rotation has coefficient `a 0 1 = 1`. -/
theorem rotA_zero_one : rotA 0 1 0 1 = 1 := by simp [rotA]

theorem rotA_one_zero : rotA 0 1 1 0 = -1 := by simp [rotA]

/-! ## 2. Coordinate derivatives of the coefficients and of products -/

theorem hasDerivAt_linCoef_line (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) (z : SpatialPoint) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => linCoef a j (Function.update z i t)) (a i j) (z i) := by
  have h : HasDerivAt (fun t : ℝ => ∑ k : Fin 3, a k j * Function.update z i t k)
      (∑ k : Fin 3, a k j * (Pi.single i (1:ℝ) : SpatialPoint) k) (z i) := by
    refine HasDerivAt.sum (fun k _ => ?_)
    exact (hasDerivAt_pi.1 (KWAngularNullLimit.hasDerivAt_update z i (z i)) k).const_mul (a k j)
  have e : (∑ k : Fin 3, a k j * (Pi.single i (1:ℝ) : SpatialPoint) k) = a i j := by
    simp [Pi.single_apply]
  rw [e] at h
  unfold linCoef
  exact h

theorem spatialCoordDeriv_linCoef (a : Fin 3 → Fin 3 → ℝ) (j i : Fin 3) (z : SpatialPoint) :
    spatialCoordDeriv (linCoef a j) z i = a i j := by
  unfold spatialCoordDeriv
  exact (hasDerivAt_linCoef_line a j z i).deriv

theorem linCoef_contDiff (a : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (linCoef a j) := by
  unfold linCoef
  exact ContDiff.sum (fun k _ => contDiff_const.mul (contDiff_apply ℝ ℝ k))

/-- Along the `i`-th coordinate line a smooth function has the literal coordinate derivative. -/
theorem hasDerivAt_line_of_contDiff {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (z : SpatialPoint) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ψ (Function.update z i t)) (spatialCoordDeriv ψ z i) (z i) := by
  have hd : DifferentiableAt ℝ ψ (Function.update z i (z i)) := hψ.differentiable (by simp) _
  have h : DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update z i t)) (z i) :=
    hd.comp (z i) (KWAngularNullLimit.hasDerivAt_update z i (z i)).differentiableAt
  unfold spatialCoordDeriv
  exact h.hasDerivAt

/-- Product rule for a linear coefficient times a smooth function, in the literal derivative. -/
theorem spatialCoordDeriv_linCoef_mul {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (a : Fin 3 → Fin 3 → ℝ) (j i : Fin 3) (z : SpatialPoint) :
    spatialCoordDeriv (fun q => linCoef a j q * ψ q) z i
      = a i j * ψ z + linCoef a j z * spatialCoordDeriv ψ z i := by
  have h := (hasDerivAt_linCoef_line a j z i).mul (hasDerivAt_line_of_contDiff hψ z i)
  simp only [Function.update_eq_self] at h
  show deriv (fun t : ℝ => linCoef a j (Function.update z i t) * ψ (Function.update z i t)) (z i) = _
  exact h.deriv

/-! ## 3. The two generator identities -/

/-- `Σ_j ∂_j c_j = Σ_j a j j = 0`: the coefficient field is divergence free. -/
theorem gen_divergence_free {a : Fin 3 → Fin 3 → ℝ} (ha : Antisym a) (z : SpatialPoint) :
    ∑ j : Fin 3, spatialCoordDeriv (linCoef a j) z j = 0 := by
  rw [Finset.sum_congr rfl (fun j _ => spatialCoordDeriv_linCoef a j j z)]
  exact Finset.sum_eq_zero fun j _ => Antisym.diag ha j

/-- `Σ_j z_j c_j(z) = 0`: the coefficient field is tangent to every sphere `|z| = const`. -/
theorem gen_radial_cancel {a : Fin 3 → Fin 3 → ℝ} (ha : Antisym a) (z : SpatialPoint) :
    ∑ j : Fin 3, z j * linCoef a j z = 0 := by
  have h00 := Antisym.diag ha 0
  have h11 := Antisym.diag ha 1
  have h22 := Antisym.diag ha 2
  have h01 := ha 0 1
  have h02 := ha 0 2
  have h12 := ha 1 2
  simp only [linCoef, Fin.sum_univ_three]
  rw [h00, h11, h22, h01, h02, h12]
  ring

/-! ## 4. The Cartesian pairing lemma -/

/-- **Cartesian pairing**: for antisymmetric `a` and smooth compactly supported `F, ψ`,
`∫ (L_a F) ψ = − ∫ F (L_a ψ)` on the full product Lebesgue volume. -/
theorem gen_pairing {a : Fin 3 → Fin 3 → ℝ} (ha : Antisym a) {F ψ : SpatialPoint → ℝ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, gen a F z * ψ z ∂(volume : Measure SpatialPoint)
      = - ∫ z, F z * gen a ψ z ∂(volume : Measure SpatialPoint) := by
  haveI : IsAddHaarMeasure (volume : Measure SpatialPoint) := isAddHaarMeasure_volume_pi (Fin 3)
  have hterm : ∀ j : Fin 3,
      ∫ z, spatialCoordDeriv F z j * (linCoef a j z * ψ z) ∂(volume : Measure SpatialPoint)
        = - ∫ z, F z * (linCoef a j z * spatialCoordDeriv ψ z j) ∂(volume : Measure SpatialPoint) := by
    intro j
    have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => linCoef a j q * ψ q) := (linCoef_contDiff a j).mul hψ
    have hcc : HasCompactSupport (fun q => linCoef a j q * ψ q) := hψc.mul_left
    rw [integral_spatialCoordDeriv_mul hF hFc hc hcc j]
    refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun z => ?_))
    beta_reduce
    rw [spatialCoordDeriv_linCoef_mul hψ a j j z, Antisym.diag ha j]
    ring
  have hL : (fun z => gen a F z * ψ z)
      = fun z => ∑ j : Fin 3, spatialCoordDeriv F z j * (linCoef a j z * ψ z) := by
    funext z; unfold gen; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  have hR : (fun z => F z * gen a ψ z)
      = fun z => ∑ j : Fin 3, F z * (linCoef a j z * spatialCoordDeriv ψ z j) := by
    funext z; unfold gen; rw [Finset.mul_sum]
  rw [hL, hR, integral_finset_sum, integral_finset_sum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun j _ => hterm j
  · intro j _
    exact (hF.continuous.mul ((linCoef_contDiff a j).continuous.mul (continuous_spatialCoordDeriv hψ j))).integrable_of_hasCompactSupport
      (hasCompactSupport_spatialCoordDeriv hψ hψc j).mul_left.mul_left
  · intro j _
    exact ((continuous_spatialCoordDeriv hF j).mul ((linCoef_contDiff a j).continuous.mul hψ.continuous)).integrable_of_hasCompactSupport
      hψc.mul_left.mul_left

/-! ## 5. Literal consumers: the rotation generators and the actual core shell -/

variable {v : SliceCorrection}

/-- The `(p,q)` rotation generator is skew on smooth compactly supported functions. -/
theorem rot_pairing (p q : Fin 3) {F ψ : SpatialPoint → ℝ}
    (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hFc : HasCompactSupport F)
    (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, gen (rotA p q) F z * ψ z ∂(volume : Measure SpatialPoint)
      = - ∫ z, F z * gen (rotA p q) ψ z ∂(volume : Measure SpatialPoint) :=
  gen_pairing (rotA_antisym p q) hF hFc hψ hψc

/-- **Actual core shell instance**: every slot, every positive sampling radius, every antisymmetric
generator, every smooth compactly supported test `ψ`. -/
theorem coreShell_gen_pairing (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot)
    {a : Fin 3 → Fin 3 → ℝ} (ha : Antisym a)
    {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, gen a (coreShell v R s) z * ψ z ∂(volume : Measure SpatialPoint)
      = - ∫ z, coreShell v R s z * gen a ψ z ∂(volume : Measure SpatialPoint) :=
  gen_pairing ha (coreShell_contDiff hv hR s) (coreShell_hasCompactSupport R s) hψ hψc

/-- Two core shells (independent fields `v w`, independent radii `R S`) paired through a rotation. -/
theorem coreShell_rot_pairing {w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    {R S : ℝ} (hR : 0 < R) (hS : 0 < S) (s s' : Slot) (p q : Fin 3) :
    ∫ z, gen (rotA p q) (coreShell v R s) z * coreShell w S s' z ∂(volume : Measure SpatialPoint)
      = - ∫ z, coreShell v R s z * gen (rotA p q) (coreShell w S s') z ∂(volume : Measure SpatialPoint) :=
  coreShell_gen_pairing hv hR s (rotA_antisym p q) (coreShell_contDiff hw hS s') (coreShell_hasCompactSupport S s')

/-! ## 6. Radial cutoffs commute with the generator (the second identity at work) -/

/-- Along a coordinate line, a radial function `g(|z|²)` has derivative `g'(|z|²) · 2 z_j`. -/
theorem hasDerivAt_radial_line {g : ℝ → ℝ} (hg : Differentiable ℝ g) (z : SpatialPoint) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => g (∑ i : Fin 3, Function.update z j t i ^ 2))
      (deriv g (∑ i : Fin 3, z i ^ 2) * (2 * z j)) (z j) := by
  have hinner : HasDerivAt (fun t : ℝ => ∑ i : Fin 3, Function.update z j t i ^ 2)
      (∑ i : Fin 3, ((2:ℕ) : ℝ) * Function.update z j (z j) i ^ (2 - 1)
        * (Pi.single j (1:ℝ) : SpatialPoint) i) (z j) := by
    refine HasDerivAt.sum fun i _ => ?_
    exact (hasDerivAt_pi.1 (KWAngularNullLimit.hasDerivAt_update z j (z j)) i).pow 2
  have e : (∑ i : Fin 3, ((2:ℕ) : ℝ) * Function.update z j (z j) i ^ (2 - 1)
        * (Pi.single j (1:ℝ) : SpatialPoint) i) = 2 * z j := by
    simp [Pi.single_apply, Function.update_eq_self]
  rw [e] at hinner
  have hout : HasDerivAt g (deriv g (∑ i : Fin 3, z i ^ 2))
      (∑ i : Fin 3, Function.update z j (z j) i ^ 2) := by
    rw [Function.update_eq_self]; exact (hg _).hasDerivAt
  exact hout.comp (z j) hinner

/-- **Radial cutoff commutation**: `L_a (g(|z|²) · F) = g(|z|²) · L_a F` for antisymmetric `a`,
differentiable `g` and smooth `F`; the derivative of the cutoff is killed by `Σ_j z_j c_j = 0`. -/
theorem gen_radial_mul {a : Fin 3 → Fin 3 → ℝ} (ha : Antisym a) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {F : SpatialPoint → ℝ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (z : SpatialPoint) :
    gen a (fun q => g (∑ i : Fin 3, q i ^ 2) * F q) z = g (∑ i : Fin 3, z i ^ 2) * gen a F z := by
  have hd : ∀ j : Fin 3, spatialCoordDeriv (fun q => g (∑ i : Fin 3, q i ^ 2) * F q) z j
      = deriv g (∑ i : Fin 3, z i ^ 2) * (2 * z j) * F z
        + g (∑ i : Fin 3, z i ^ 2) * spatialCoordDeriv F z j := by
    intro j
    have h := (hasDerivAt_radial_line hg z j).mul (hasDerivAt_line_of_contDiff hF z j)
    simp only [Function.update_eq_self] at h
    show deriv (fun t : ℝ => g (∑ i : Fin 3, Function.update z j t i ^ 2) * F (Function.update z j t)) (z j) = _
    exact h.deriv
  unfold gen
  simp only [hd]
  have h := gen_radial_cancel ha z
  calc ∑ j : Fin 3, linCoef a j z * (deriv g (∑ i : Fin 3, z i ^ 2) * (2 * z j) * F z
          + g (∑ i : Fin 3, z i ^ 2) * spatialCoordDeriv F z j)
      = (2 * deriv g (∑ i : Fin 3, z i ^ 2) * F z) * (∑ j : Fin 3, z j * linCoef a j z)
          + g (∑ i : Fin 3, z i ^ 2) * ∑ j : Fin 3, linCoef a j z * spatialCoordDeriv F z j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
    _ = g (∑ i : Fin 3, z i ^ 2) * ∑ j : Fin 3, linCoef a j z * spatialCoordDeriv F z j := by
        rw [h, mul_zero, zero_add]

/-- The generator annihilates every radial function. -/
theorem gen_radial_function {a : Fin 3 → Fin 3 → ℝ} (ha : Antisym a) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (z : SpatialPoint) :
    gen a (fun q => g (∑ i : Fin 3, q i ^ 2)) z = 0 := by
  have h := gen_radial_mul ha hg contDiff_const (F := fun _ => (1:ℝ)) z
  simp only [mul_one] at h
  rw [h]
  unfold gen spatialCoordDeriv
  simp

end KWRotationShell

#print axioms KWRotationShell.rotA_antisym
#print axioms KWRotationShell.rotA_zero_one
#print axioms KWRotationShell.spatialCoordDeriv_linCoef_mul
#print axioms KWRotationShell.gen_divergence_free
#print axioms KWRotationShell.gen_radial_cancel
#print axioms KWRotationShell.gen_pairing
#print axioms KWRotationShell.coreShell_gen_pairing
#print axioms KWRotationShell.coreShell_rot_pairing
#print axioms KWRotationShell.gen_radial_mul
#print axioms KWRotationShell.gen_radial_function
