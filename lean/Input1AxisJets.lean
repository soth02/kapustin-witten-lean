import Input1EulerRay076
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717
open scoped Topology ContDiff
namespace Input1AxisJets

noncomputable def z (x : Space) : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)

private theorem euler (d : ℝ) (W : Space → ℂ) (x : Space) (hW : DifferentiableAt ℝ W x)
    (hom : ∀ c : ℝ, 0 < c → W (c • x) = c ^ d • W x) :
    fderiv ℝ W x x = d • W x := by
  have hray : HasDerivAt (fun c : ℝ => c • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have hleft : HasDerivAt (fun c : ℝ => W (c • x)) (fderiv ℝ W x x) 1 := by
    have h : HasFDerivAt W (fderiv ℝ W x) ((1 : ℝ) • x) := by simpa using hW.hasFDerivAt
    exact h.comp_hasDerivAt 1 hray
  have hright : HasDerivAt (fun c : ℝ => c^d • W x) (d • W x) 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := d) (Or.inl one_ne_zero)).smul_const (W x)
  have he : (fun c : ℝ => W (c • x)) =ᶠ[𝓝 1] (fun c : ℝ => c^d • W x) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with c hc using hom c hc
  exact hleft.deriv.symm.trans (he.deriv_eq.trans hright.deriv)

/-- A homogeneous smooth numerator with a vertically differentiated quadratic zero
has no constant or linear jet on the axis, except at its two resonant degrees. -/
theorem axis_jet (d : ℝ) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (W B : Space → ℂ)
    (hs : ContDiffOn ℝ ∞ W {x : Space | 0 < x 2})
    (hom : ∀ c : ℝ, 0 < c → ∀ x : Space, 0 < x 2 → W (c • x) = c ^ d • W x)
    (hvertical : ∀ x : Space, 0 < x 2 → fderiv ℝ W x (sigma 2) = (z x)^2 * B x)
    (q : Space) (hq : 0 < q 2) (hx : q 0 = 0) (hy : q 1 = 0)
    (hB : DifferentiableAt ℝ B q) : W q = 0 ∧ fderiv ℝ W q = 0 := by
  have hopen : IsOpen {x : Space | 0 < x 2} := isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hreg (x : Space) (hp : 0 < x 2) := hs.contDiffAt (hopen.mem_nhds hp)
  have hW := (hreg q hq).differentiableAt (by simp)
  have hL := ((hreg q hq).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hz : z q = 0 := by simp [z,hx,hy]
  have hqrepr : q = q 2 • sigma 2 := by
    ext i
    fin_cases i <;> simp [sigma, EuclideanSpace.single_apply, hx, hy]
  have ev (x : Space) (hp : 0 < x 2) := euler d W x ((hreg x hp).differentiableAt (by simp))
    (fun c hc => hom c hc x hp)
  have h0 : fderiv ℝ W q (sigma 2) = 0 := by rw [hvertical q hq,hz]; simp
  have hv := ev q hq
  nth_rw 2 [hqrepr] at hv
  rw [map_smul, h0, smul_zero] at hv
  have hWzero : W q = 0 := (smul_eq_zero.mp hv.symm).resolve_left hd0
  refine ⟨hWzero, ?_⟩
  have heuler : (fun x : Space => fderiv ℝ W x x) =ᶠ[𝓝 q] fun x => d • W x := by
    filter_upwards [hopen.mem_nhds hq] with x hp using ev x hp
  have hV : (fun x : Space => fderiv ℝ W x (sigma 2)) =ᶠ[𝓝 q] fun x => (z x)^2 * B x := by
    filter_upwards [hopen.mem_nhds hq] with x hp using hvertical x hp
  have dz : DifferentiableAt ℝ z q :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3))).differentiableAt).add
      (differentiableAt_const Complex.I |>.mul (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3))).differentiableAt)
  have vz : fderiv ℝ (fun x => (z x)^2 * B x) q = 0 := by
    ext v
    simp [pow_two, fderiv_mul, dz, dz.mul dz, hB, hz, ContinuousLinearMap.smul_apply]
  apply ContinuousLinearMap.ext
  intro v
  have hvl := congrArg (fun L : Space →L[ℝ] ℂ => L v) (hV.fderiv_eq.trans vz)
  have he := congrArg (fun L : Space →L[ℝ] ℂ => L v) heuler.fderiv_eq
  rw [fderiv_clm_apply (u := fun _ : Space => sigma 2) hL (differentiableAt_const _)] at hvl
  simp only [ContinuousLinearMap.flip_apply, fderiv_const, fderiv_id, ContinuousLinearMap.zero_apply,
    map_zero, zero_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.id_apply] at hvl
  rw [fderiv_clm_apply (u := fun y : Space => y) hL differentiableAt_id] at he
  simp only [ContinuousLinearMap.flip_apply, fderiv_id, fderiv_const_smul hW,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smul_apply] at he
  have hlast : (fderiv ℝ (fderiv ℝ W) q v) q = 0 := by
    change fderiv ℝ W q (0 : Space) + (fderiv ℝ (fderiv ℝ W) q v) (sigma 2) = 0 at hvl
    rw [map_zero, zero_add] at hvl
    conv_lhs => arg 2; rw [hqrepr]
    rw [map_smul, hvl, smul_zero]
  rw [hlast] at he
  simp only [zero_add, add_zero, fderiv_id', ContinuousLinearMap.id_apply] at he
  have hn : (d - 1) • (fderiv ℝ W q v) = 0 := by rw [sub_smul, one_smul, ← he, sub_self]
  exact (smul_eq_zero.mp hn).resolve_left (sub_ne_zero.mpr hd1)

end Input1AxisJets
#print axioms Input1AxisJets.axis_jet
