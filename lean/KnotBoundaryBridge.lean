import BoundaryConclusions
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Reconstruction of the static knot field limit from explicit scalar-value
and weighted actual-gradient limits. The angular set is the entire positive
hemisphere, with no lower bound on its height coordinate. No scalar boundary
regularity or existence theorem is asserted here. -/
noncomputable section
namespace KWTargetKnotBoundary
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWStaticKWReconstruction
open Filter Set
open scoped Topology

private theorem center_sq (d : Data) (j : Fin 2) : (center d j)^2 = d.a^2 := by
  simp only [KWTargetApproximation.center]; split_ifs <;> ring

private theorem center_abs (d : Data) (j : Fin 2) (ha : 0 < d.a) :
    |2*center d j| = 2*d.a := by
  fin_cases j <;> simp [KWTargetApproximation.center,abs_mul,abs_of_pos ha]

private theorem polynomial_parts (d : Data) (p : Point) :
    Pr d p = (p 1)^2-(p 2)^2-d.a^2 ∧
    KWTargetApproximation.Pi d p = 2*p 1*p 2 := by
  simp [Pr,KWTargetApproximation.Pi,KWScalarCoordinateBridge.polyRe,
    KWScalarCoordinateBridge.polyIm,KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,roots,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  constructor <;> ring

private theorem angular_bound (w : Fin 3 → ℝ) (hw : w ∈ hemisphere) (i : Fin 3) :
    |w i| ≤ 1 := by
  have hs := hw.1
  have h0 := sq_nonneg (w 0)
  have h1 := sq_nonneg (w 1)
  have h2 := sq_nonneg (w 2)
  apply abs_le.mpr
  fin_cases i <;> dsimp <;> constructor <;> nlinarith

private theorem distance_at (d : Data) (j : Fin 2) (r : ℝ) (q : ℝ × (Fin 3 → ℝ))
    (hr : 0 < r) (hw : q.2 ∈ hemisphere) :
    distance d j (knotPoint d j r q) = r := by
  have hs := hw.1
  change Real.sqrt ((center d j+r*q.2 0-center d j)^2+(r*q.2 1)^2+(r*q.2 2)^2) = r
  have he : (center d j+r*q.2 0-center d j)^2+(r*q.2 1)^2+(r*q.2 2)^2=r^2 := by
    nlinarith [congrArg (fun x : ℝ => r^2*x) hs]
  rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hr]

private theorem knotRead_zero (d : Data) (j : Fin 2) (field : Correction) (p : Point) :
    knotRead d 0 j field p = correctionValue field p := by
  have he : fermiExtension d 0 j p = p := by
    funext i
    fin_cases i <;> simp [fermiExtension,fermiMap_zero,extendPoint,boundaryPoint]
  simp [knotRead,fermiFrame_zero,frameRead_id,he,correctionValue]

/-- The signed root factor is retained; the quadratic polynomial remainder
is computed from the actual frozen two-root polynomial. -/
theorem normalized_numerators (d : Data) (j : Fin 2) (ha : 0 < d.a)
    (r : ℝ) (q : ℝ × (Fin 3 → ℝ)) (hr : 0 < r) (hw : q.2 ∈ hemisphere) :
    let p := knotPoint d j r q
    let e := U d p-knotScalar d j p
    p 3*(Real.exp (-U d p)*Pr d p-
      Real.exp (-knotScalar d j p)*knotReal d j p) =
      (Real.exp (-e)-1)*(2*center d j/|2*center d j| *q.2 0)+
        (r*Real.exp (-e))*(1/|2*center d j| *((q.2 0)^2-(q.2 1)^2)) ∧
    p 3*(Real.exp (-U d p)*KWTargetApproximation.Pi d p-
      Real.exp (-knotScalar d j p)*knotImag d j p) =
      (Real.exp (-e)-1)*(2*center d j/|2*center d j| *q.2 1)+
        (r*Real.exp (-e))*(1/|2*center d j| *(2*q.2 0*q.2 1)) := by
  dsimp only
  let p := knotPoint d j r q
  have hy : 0 < p 3 := by simpa [p,knotPoint] using mul_pos hr hw.2
  have hc : 0 < |2*center d j| := by rw [center_abs d j ha]; positivity
  have hd : distance d j p = r := distance_at d j r q hr hw
  have hp : 0 < |2*center d j| *p 3*r := mul_pos (mul_pos hc hy) hr
  have hex : Real.exp (-knotScalar d j p) = (|2*center d j| *p 3*r)⁻¹ := by
    rw [knotScalar,hd,Real.exp_neg,Real.exp_log hp]
  have heU : Real.exp (-U d p) =
      Real.exp (-(U d p-knotScalar d j p))*Real.exp (-knotScalar d j p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hparts := polynomial_parts d p
  have hs := center_sq d j
  change p 3*(_-_)=_ ∧ p 3*(_-_)=_
  rw [heU,hex,hparts.1,hparts.2]
  simp only [knotReal,knotImag,p,knotPoint,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  rw [← hs]
  constructor <;> field_simp [ne_of_gt hc,ne_of_gt hr,ne_of_gt hw.2] <;> ring

private theorem fixed_knot_limit (d : Data) (j : Fin 2) (ha : 0 < d.a) (l u : ℝ)
    (hv : TendstoUniformlyOn
      (fun r q => U d (knotPoint d j r q)-knotScalar d j (knotPoint d j r q))
      (fun _ => 0) (𝓝[>] 0) (Icc l u ×ˢ hemisphere))
    (hg : ∀ k : Fin 3, TendstoUniformlyOn
      (fun r q => (r*q.2 2)*(gradient (U d) k (knotPoint d j r q)-
        gradient (knotScalar d j) k (knotPoint d j r q)))
      (fun _ => 0) (𝓝[>] 0) (Icc l u ×ˢ hemisphere)) :
    TendstoUniformlyOn (fun r q => (r*q.2 2) •
      (knotRead d 0 j (staticBackground d) (knotPoint d j r q)-
        correctionValue (knotModel d j) (knotPoint d j r q)))
      (fun _ => 0) (𝓝[>] 0) (Icc l u ×ˢ hemisphere) := by
  let S := Icc l u ×ˢ hemisphere
  let L : Filter (ℝ × (ℝ × (Fin 3 → ℝ))) := (𝓝[>] 0) ×ˢ 𝓟 S
  let e := fun z : ℝ × (ℝ × (Fin 3 → ℝ)) =>
    U d (knotPoint d j z.1 z.2)-knotScalar d j (knotPoint d j z.1 z.2)
  have he : Tendsto e L (𝓝 0) := tendsto_prod_principal_iff.mpr hv
  have hx : Tendsto (fun z => Real.exp (-e z)) L (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto (-0)).comp he.neg
  have hm : Tendsto (fun z => Real.exp (-e z)-1) L (𝓝 0) := by
    simpa using hx.sub_const 1
  have hr : Tendsto (fun z : ℝ × (ℝ × (Fin 3 → ℝ)) => z.1) L (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hgood : ∀ᶠ z in L, 0 < z.1 ∧ z.2 ∈ S := by
    exact (eventually_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0).prod_mk
      (eventually_principal.mpr fun _ h => h)
  have hb (i : Fin 3) : IsBoundedUnder (· ≤ ·) L
      (norm ∘ (fun z : ℝ × (ℝ × (Fin 3 → ℝ)) => z.2.2 i)) := by
    apply isBoundedUnder_of_eventually_le (a := (1 : ℝ))
    filter_upwards [hgood] with z hz
    exact angular_bound z.2.2 hz.2.2 i
  have hl : Tendsto (fun z => (Real.exp (-e z)-1)*(2*center d j/|2*center d j|))
      L (𝓝 0) := by simpa using hm.mul_const (2*center d j/|2*center d j|)
  have hq : Tendsto (fun z => (z.1*Real.exp (-e z))/|2*center d j|) L (𝓝 0) := by
    simpa using (hr.mul hx).div_const |2*center d j|
  have hreal : Tendsto (fun z =>
      (Real.exp (-e z)-1)*(2*center d j/|2*center d j|)*z.2.2 0+
      ((z.1*Real.exp (-e z))/|2*center d j|)*z.2.2 0*z.2.2 0-
      ((z.1*Real.exp (-e z))/|2*center d j|)*z.2.2 1*z.2.2 1) L (𝓝 0) := by
    simpa using ((hl.zero_mul_isBoundedUnder_le (hb 0)).add
      ((hq.zero_mul_isBoundedUnder_le (hb 0)).zero_mul_isBoundedUnder_le (hb 0))).sub
      ((hq.zero_mul_isBoundedUnder_le (hb 1)).zero_mul_isBoundedUnder_le (hb 1))
  have himag : Tendsto (fun z =>
      (Real.exp (-e z)-1)*(2*center d j/|2*center d j|)*z.2.2 1+
      2*(((z.1*Real.exp (-e z))/|2*center d j|)*z.2.2 0*z.2.2 1)) L (𝓝 0) := by
    simpa using (hl.zero_mul_isBoundedUnder_le (hb 1)).add
      (((hq.zero_mul_isBoundedUnder_le (hb 0)).zero_mul_isBoundedUnder_le (hb 1)).const_mul 2)
  have hnreal : Tendsto (fun z : ℝ × (ℝ × (Fin 3 → ℝ)) =>
      let p := knotPoint d j z.1 z.2
      (z.1*z.2.2 2)*(Real.exp (-U d p)*Pr d p-
        Real.exp (-knotScalar d j p)*knotReal d j p)) L (𝓝 0) := by
    apply hreal.congr'
    filter_upwards [hgood] with z hz
    have hn := (normalized_numerators d j ha z.1 z.2 hz.1 hz.2.2).1
    dsimp only at hn ⊢
    change _ = (knotPoint d j z.1 z.2) 3*(_-_)
    rw [hn]
    dsimp only [e]
    ring
  have hnimag : Tendsto (fun z : ℝ × (ℝ × (Fin 3 → ℝ)) =>
      let p := knotPoint d j z.1 z.2
      (z.1*z.2.2 2)*(Real.exp (-U d p)*KWTargetApproximation.Pi d p-
        Real.exp (-knotScalar d j p)*knotImag d j p)) L (𝓝 0) := by
    apply himag.congr'
    filter_upwards [hgood] with z hz
    have hn := (normalized_numerators d j ha z.1 z.2 hz.1 hz.2.2).2
    dsimp only at hn ⊢
    change _ = (knotPoint d j z.1 z.2) 3*(_-_)
    rw [hn]
    dsimp only [e]
    ring
  have hgradient (k : Fin 3) : Tendsto
      (fun z : ℝ × (ℝ × (Fin 3 → ℝ)) => (z.1*z.2.2 2)*
        (gradient (U d) k (knotPoint d j z.1 z.2)-
          gradient (knotScalar d j) k (knotPoint d j z.1 z.2))) L (𝓝 0) :=
    tendsto_prod_principal_iff.mpr (hg k)
  apply tendsto_prod_principal_iff.mp
  apply Tendsto.prodMk_nhds
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    fin_cases i <;> fin_cases k <;>
      simp [Function.uncurry_apply_pair,knotRead_zero,staticBackground,knotModel,
        correctionValue,Prod.smul_fst,Prod.fst_sub,Pi.smul_apply,Pi.sub_apply,
        connection,KWStaticKWDerivatives.reconstructedA,KWStaticKWAlgebra.staticA,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Pi.zero_apply,
        smul_eq_mul,sub_zero,sub_self,mul_zero] <;>
      first | exact tendsto_const_nhds | exact hgradient 1 |
        simpa only [neg_sub_neg,neg_sub,mul_sub,neg_mul,mul_neg,neg_zero,sub_eq_add_neg,mul_add,add_comm,neg_add_rev,neg_neg] using (hgradient 0).neg
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    fin_cases i <;> fin_cases k <;>
      simp [Function.uncurry_apply_pair,knotRead_zero,staticBackground,knotModel,
        correctionValue,Prod.smul_snd,Prod.snd_sub,Pi.smul_apply,Pi.sub_apply,
        higgs,KWStaticKWDerivatives.reconstructedPhi,KWStaticKWAlgebra.staticPhi,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
        Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Pi.zero_apply,
        smul_eq_mul,sub_zero,sub_self,mul_zero] <;>
      first | exact tendsto_const_nhds | exact hgradient 2 | exact hnreal | exact hnimag |
        simpa only [neg_sub_neg,neg_sub,mul_sub,neg_mul,mul_neg,neg_zero,sub_eq_add_neg,mul_add,add_comm,neg_add_rev,neg_neg] using hnimag.neg

/-- Explicit scalar and weighted-gradient limits imply the actual static K1
field limit. These are uniform limits on the full positive hemisphere, not
limits on angular compact subsets. The PDE and these scalar estimates are
not proved or replaced by a field-level hypothesis. -/
theorem K1_of_scalar_limits (d : Data) (ha : 0 < d.a)
    (hv : ∀ j : Fin 2, ∀ l u : ℝ, l ≤ u → TendstoUniformlyOn
      (fun r q => U d (knotPoint d j r q)-knotScalar d j (knotPoint d j r q))
      (fun _ => 0) (𝓝[>] 0) (Icc l u ×ˢ hemisphere))
    (hg : ∀ j : Fin 2, ∀ l u : ℝ, l ≤ u → ∀ k : Fin 3, TendstoUniformlyOn
      (fun r q => (r*q.2 2)*(gradient (U d) k (knotPoint d j r q)-
        gradient (knotScalar d j) k (knotPoint d j r q)))
      (fun _ => 0) (𝓝[>] 0) (Icc l u ×ˢ hemisphere)) :
    K1 d 0 (staticBackground d) := by
  intro j l u hlu
  exact fixed_knot_limit d j ha l u (hv j l u hlu) (hg j l u hlu)

end KWTargetKnotBoundary
