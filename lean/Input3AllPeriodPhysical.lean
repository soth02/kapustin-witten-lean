import Input3AllPeriodWave
import Input3AllPeriodTop
import MWLitSpModeOdeIffLphysSlabLean805Mat

open KWTargetPerturbation KWMW268 GmOffDiagSym159 Input3SeparatedKernel CubeOrthogonality1160
open MWLitLprimePhysicalLinearMap772 MWLitSpModeContract784 MWLitSpModeOdeIffLphysSlabLean805
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

noncomputable def readColumn (v : Fin 24) : M24 →L[ℝ] KWFmu370.St :=
  LinearMap.toContinuousLinearMap (KWXprimeU0.flat.symm.toLinearMap.comp (show M24 →ₗ[ℝ] (Fin 24 → ℝ) from {
    toFun := fun M u => (M u v).re
    map_add' := fun M N => by ext u; rfl
    map_smul' := fun t M => by ext u; change (t • M u v).re=t*(M u v).re; rw [Complex.real_smul,Complex.mul_re];simp
  }))

theorem flat_read (v : Fin 24) (M : M24) : KWXprimeU0.flat (readColumn v M) = fun u => (M u v).re :=
  KWXprimeU0.flat.apply_symm_apply _

theorem flat_read_mul (B : Matrix (Fin 24) (Fin 24) ℚ) (v : Fin 24) (W : M24) :
    KWXprimeU0.flat (readColumn v (cR B * W)) = (cast24 B).mulVec (KWXprimeU0.flat (readColumn v W)) := by
  rw [flat_read,flat_read]
  funext u
  simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,Complex.re_sum,cR,cast24,Complex.mul_re]

theorem flat_M (j : Fin 4) (w : KWFmu370.St) :
    KWXprimeU0.flat (Mop j w)=(cast24 (KWXprimeU0.M j)).mulVec (KWXprimeU0.flat w) := by
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  rw [LinearEquiv.apply_symm_apply];rfl

theorem flat_B (w : KWFmu370.St) :
    KWXprimeU0.flat (B1op w)=(cast24 KWXprimeU0.B1).mulVec (KWXprimeU0.flat w) := by
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  rw [LinearEquiv.apply_symm_apply];rfl

theorem decode_J (j : Fin 3) (v : Fin 24) (W : M24) :
    Mop 3 (readColumn v (Jc j * W)) = Mop j.castSucc (readColumn v W) := by
  apply KWXprimeU0.flat.injective
  rw [flat_M, flat_M,show Jc j = cR (Jcoord j) from rfl,flat_read_mul,M3_mulVec_Jcoord]

theorem decode_A (v : Fin 24) (W : M24) :
    Mop 3 (readColumn v (Ac * W)) = -B1op (readColumn v W) := by
  apply KWXprimeU0.flat.injective
  rw [flat_M,map_neg,flat_B,show Ac = cR KWXprimeU0.Acoord from rfl,flat_read_mul,M3_mulVec_Acoord]

theorem decoded_equation (v : Fin 24) (W Dy : M24) (Dx : Fin 3 → M24) (y : ℝ)
    (h : Dy + (∑ j : Fin 3,Jc j * Dx j) = (((y⁻¹:ℝ):ℂ) • Ac) * W) :
    Jop ((∑ j : Fin 3, Mop j.castSucc (readColumn v (Dx j))) + Mop 3 (readColumn v Dy) + y⁻¹ • B1op (readColumn v W))=0 := by
  have e := congrArg (fun B => Mop 3 (readColumn v B)) h
  rw [Matrix.smul_mul,show (((y⁻¹:ℝ):ℂ) • (Ac*W)) = (y⁻¹:ℝ) • (Ac*W) from by ext i j;exact (Complex.real_smul ..).symm] at e
  simp only [map_add,map_sum,map_smul,decode_J,decode_A,smul_neg] at e
  rw [Jop_apply,add_comm _ (Mop 3 _),e,neg_add_cancel]

theorem read_deriv {v : Fin 24} {f : ℝ → M24} {D : M24} {t : ℝ}
    (h : ∀ u, HasDerivAt (fun z => f z u v) (D u v) t) :
    HasDerivAt (fun z => readColumn v (f z)) (readColumn v D) t := by
  let U : (Fin 24→ℝ) →L[ℝ] KWFmu370.St := KWXprimeU0.flat.symm.toLinearMap.toContinuousLinearMap
  have hh : HasDerivAt (fun z u => (f z u v).re) (fun u => (D u v).re) t := by
    apply hasDerivAt_pi.mpr;intro u
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (f:=fun z => f z u v) t (h u)
  exact U.hasFDerivAt.comp_hasDerivAt (f:=fun z u => (f z u v).re) t hh

attribute [local irreducible] readColumn wave in
theorem read_horizontal (k : ℕ) (n : Lattice) (x : Space) (y s : ℝ) (j : Fin 3) (v : Fin 24) :
    HasDerivAt (fun t : ℝ => readColumn v (wave k n (x+Pi.single j t) y s))
      (readColumn v ((Complex.I*(frequency k n j:ℂ)) • wave k n x y s)) (0:ℝ) :=
  read_deriv (f := fun t : ℝ => wave k n (x+Pi.single j t) y s) (v:=v)
    (D := (Complex.I*(frequency k n j:ℂ)) • wave k n x y s) (t:=(0:ℝ)) (fun u => horiz_deriv k n x y s j u v)

attribute [local irreducible] readColumn wave in
theorem read_vertical (k : ℕ) (n : Lattice) (x : Space) {y s : ℝ} (hy : 0<y) (hys : y≠s) (v : Fin 24) :
    HasDerivAt (fun t : ℝ => readColumn v (wave k n x t s))
      (readColumn v (generator k n y * wave k n x y s)) y :=
  read_deriv (f := fun t : ℝ => wave k n x t s) (v:=v)
    (D := generator k n y * wave k n x y s) (t:=y) (fun u => vert_deriv k n x hy hys u v)

attribute [local irreducible] readColumn wave in
theorem real_equation (k : ℕ) (n : Lattice) (x : Space) {y s : ℝ} (hy : 0<y) (hys : y≠s) (v : Fin 24) :
    Jop ((∑ j : Fin 3,Mop j.castSucc (deriv (fun t => readColumn v (wave k n (x+Pi.single j t) y s)) 0)) +
      Mop 3 (deriv (fun t => readColumn v (wave k n x t s)) y) + y⁻¹ • B1op (readColumn v (wave k n x y s)))=0 := by
  simp only [fun j => (read_horizontal k n x y s j v).deriv,(read_vertical k n x hy hys v).deriv]
  apply decoded_equation
  simp only [Matrix.mul_smul,generator,add_mul,symbol,Matrix.smul_mul,Finset.sum_mul,
    Finset.smul_sum,smul_smul,neg_mul,neg_smul,Finset.sum_neg_distrib]
  abel

theorem torus_field (k : ℕ) (n : Lattice) (s : ℝ) (v : Fin 24) (p : Point) (hp : p∈Q0box k) :
    T268 k (torusState k n s v) p = readColumn v (wave k n (fun j => p j.castSucc) (p 3) s) := by
  apply KWXprimeU0.flat.injective
  rw [state_chart k n s v p hp,flat_read]

theorem projected_read (v : Fin 24) (W : M24) (h : cR KWXprimeU0.PiCoord * W=0) :
    KWXprimeU0.PiPlus (readColumn v W) = 0 := by
  apply KWXprimeU0.flat.injective
  rw [map_zero]
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = 0
  rw [LinearEquiv.apply_symm_apply]
  change (cast24 KWXprimeU0.PiCoord).mulVec (KWXprimeU0.flat (readColumn v W)) = 0
  rw [←flat_read_mul,h,map_zero,map_zero]

theorem upper_trace (k : ℕ) (n : Lattice) (x : Space) {s : ℝ} (hs : s<4) (v : Fin 24) :
    Filter.Tendsto (fun y => KWXprimeU0.PiPlus (readColumn v (wave k n x y s))) (𝓝[<] 4) (𝓝 0) := by
  have ht : wave k n x 4 s = phase (a k) n x • branch true k n 4 s := by simp [wave,joined,hs.le]
  have hz : KWXprimeU0.PiPlus (readColumn v (wave k n x 4 s))=0 := projected_read v _ (by
    rw [ht,Matrix.mul_smul,projected_top,smul_zero])
  have hw : ContinuousAt (fun y : ℝ => wave k n x y s) 4 := by
    apply continuousAt_pi.mpr;intro i;apply continuousAt_pi.mpr;intro j
    exact (vert_deriv k n x (by norm_num : (0:ℝ)<4) hs.ne' i j).continuousAt
  rw [←hz]
  exact (KWXprimeX3b361.projected.continuous.continuousAt.comp ((readColumn v).continuous.continuousAt.comp hw)).tendsto.mono_left nhdsWithin_le_nhds

end Input3AllPeriod
