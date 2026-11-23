import Input3SlopeFreqOperator
import Input3NormalSeam
import Input3SlopeNormalResidual

open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel
open Input3PhysicalKernel Input3Shell GmAffineEntrySumNorm1301
open Filter Set
open scoped Topology BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

private theorem mode_mixed (j : Fin 3) (n : Lattice) (k l : Fin 24) {y s : ℝ}
    (hy : 0<y) (hy4 : y<4) (hs : 0<s) (hs4 : s<4) (hne : y≠s) :
    HasDerivAt (fun t : ℝ => Input3SeparatedKernel.coeff j.succ.castSucc t s n k l)
      (xiFactor j n*Input3SeparatedKernel.coeff 0 y s n k l +
       xiFactor j n*Input3SeparatedKernel.coeff 4 y s n k l) y := by
  have hval := Input3NormalReconstruction.modes s hs hs4 n k l y hy hy4 hne
  have htime := (hasDerivAt_id y).ofReal_comp
  have h := (htime.mul_const (xiFactor j n)).mul hval
  have hz : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he : (fun t : ℝ => Input3SeparatedKernel.coeff j.succ.castSucc t s n k l) =
      (fun t : ℝ => ((t:ℂ)*xiFactor j n)*Input3SeparatedKernel.coeff 0 t s n k l) := by
    funext t
    rw [Input3TangentialDerivative.coefficient_derivative_row,Complex.ofReal_mul]
    dsimp [xiFactor];ring
  rw [he]
  convert h using 1
  simp only [one_mul,Complex.real_smul,Complex.ofReal_inv,id_eq]
  field_simp
  ring

/-- Termwise normal differentiation of a tangential weighted row contributes *both*
the derivative of the weight and the horizontal Fourier multiplier of the normal row. -/
theorem mixed_entry (j : Fin 3) {y s : ℝ} (hy : 0<y) (hy4 : y<4)
    (hs : 0<s) (hs4 : s<4) (hne : y≠s) (r : Tangent) (k l : Fin 24) :
    HasDerivAt (fun t : ℝ => Input3SeparatedKernel.kernel j.succ.castSucc t s r k l)
      (freqEntry 0 j y s r k l + freqEntry 4 j y s r k l) y := by
  let g := |y-s|/2
  have hne' : 0 < |y-s| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hg : 0<g := half_pos hne'
  let U := {t : ℝ | 0<t ∧ t<4 ∧ g < |t-s|}
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_id).inter
    ((isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs))
  obtain ⟨ε,hε,hU⟩ := Metric.isOpen_iff.mp hu y ⟨hy,hy4,half_lt_self hne'⟩
  have hg4 : g≤4 := by
    have hab : |y-s|≤4 := abs_le.mpr ⟨by linarith,by linarith⟩
    dsimp [g];linarith
  obtain ⟨A,hA,h⟩ := weighted_envelope
  obtain ⟨_,_,H⟩ := Input3UniformCollarSums.mass
  let K := A*g⁻¹*(1+4*4/g)
  let w := fun n : Lattice => K*Real.exp (-(lam n*g)/4)
  have hw : Summable w := (H g hg hg4).1.mul_left K
  let T (i : Fin 5) (n : Lattice) (t : ℝ) := (1/216:ℂ)*(ephase r n*(xiFactor j n*Input3SeparatedKernel.coeff i t s n k l))
  let f (n : Lattice) (t : ℝ) := (1/216:ℂ)*(ephase r n*Input3SeparatedKernel.coeff j.succ.castSucc t s n k l)
  let v (n : Lattice) (t : ℝ) := T 0 n t+T 4 n t
  have data (t : ℝ) (ht : t ∈ Metric.ball y ε) : 0<t ∧ t<4 ∧ t≠s := by
    obtain ⟨h1,h2,h3⟩ := hU ht
    exact ⟨h1,h2,sub_ne_zero.mp (abs_pos.mp (hg.trans h3))⟩
  have hd (n : Lattice) (t : ℝ) (ht : t∈Metric.ball y ε) : HasDerivAt (f n) (v n t) t := by
    obtain ⟨h1,h2,h3⟩ := data t ht
    simpa only [f,v,T,mul_add] using ((mode_mixed j n k l h1 h2 hs hs4 h3).const_mul (ephase r n)).const_mul (1/216:ℂ)
  have htDom (i : Fin 5) (n : Lattice) (t : ℝ) (ht : t∈Metric.ball y ε) : ‖T i n t‖ ≤ w n := by
    obtain ⟨h1,h2,h3⟩ := hU ht
    apply (entry_majorant i j t s r k l n).trans
    apply (h i j t s g h1 h2.le hs hs4.le hg h3.le n).trans
    dsimp [K,w]
    gcongr
  have hb (n : Lattice) (t : ℝ) (ht : t∈Metric.ball y ε) : ‖v n t‖ ≤ w n+w n :=
    (norm_add_le _ _).trans (add_le_add (htDom 0 n t ht) (htDom 4 n t ht))
  have ha (t : ℝ) (ht : t∈Metric.ball y ε) : HasSum (fun n => f n t) (Input3SeparatedKernel.kernel j.succ.castSucc t s r k l) := by
    obtain ⟨h1,h2,h3⟩ := data t ht
    exact entry_series _ h1 h2 hs hs4 h3 k l r
  have hsum : HasSum (fun n => v n y) (freqEntry 0 j y s r k l + freqEntry 4 j y s r k l) :=
    (freq_sum 0 j hy hy4 hs hs4 hne r k l).add (freq_sum 4 j hy hy4 hs hs4 hne r k l)
  have hyB := Metric.mem_ball_self hε (x:=y)
  rw [←hsum.tsum_eq]
  apply (hasDerivAt_tsum_of_isPreconnected (hw.add hw) Metric.isOpen_ball
    (convex_ball y ε).isPreconnected hd hb hyB (ha y hyB).summable hyB).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds y hε] with t ht using (ha t ht).tsum_eq.symm

theorem physical_mixed (j : Fin 3) {p q : Point} (hp : p∈KWMW272.Slab)
    (hq : q∈KWMW272.Slab) (hne : p 3≠q 3) :
    HasDerivAt (fun t : ℝ => physical j.succ.castSucc (p+Pi.single 3 t) q)
      (freqOp 0 j p q + freqOp 4 j p q) 0 := by
  have hg : Guard p q := ⟨hp,hq,(guard_iff _ _).2 (Or.inr hne)⟩
  let r := disp p q
  let D := fun i k l => (freqEntry i j (p 3) (q 3) r k l).re
  have hmat : HasDerivAt (fun t : ℝ => realRow j.succ.castSucc r (p 3 + t) (q 3)) (D 0 + D 4) 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    apply hasDerivAt_pi.mpr
    intro l
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (p 3) (mixed_entry j hp.1 hp.2 hq.1 hq.2 hne r k l)
    have ht : HasDerivAt (fun t : ℝ => p 3+t) 1 0 := (hasDerivAt_id 0).const_add _
    have hh := h.scomp_of_eq 0 ht (add_zero _).symm
    simpa only [Function.comp_def,one_smul,Complex.reCLM_apply,Complex.add_re] using hh
  change HasDerivAt _ (GmLiftAssy269.liftL269 (D 0)+GmLiftAssy269.liftL269 (D 4)) _
  rw [←map_add]
  apply (lift_derivative hmat).congr_of_eventuallyEq
  filter_upwards [near_guard p q hg 3] with t ht
  have e : disp (p+Pi.single 3 t) q = r := by
    funext a
    have ha : a.castSucc≠(3:Fin 4) := Fin.castSucc_ne_last a
    simp [disp,r,Pi.single_apply,ha,Ne.symm ha]
  rw [onGuard _ _ _ ht.1 ht.2.1 ht.2.2,e]
  simp

end Input3NearSlope
