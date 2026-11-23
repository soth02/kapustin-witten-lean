import Input1Case2Quotient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717
open scoped ContDiff Topology
namespace Input1Case2Calculus

def D (j : Fin 3) (f : Space → ℂ) (x : Space) : ℂ := fderiv ℝ f x (sigma j)
def Dplus (f : Space → ℂ) (x : Space) := D 0 f x + Complex.I * D 1 f x
def lap (f : Space → ℂ) (x : Space) := ∑ j : Fin 3, D j (D j f) x

theorem D_clm {psi : Space → V} {q : Space} (h : DifferentiableAt ℝ psi q) (j : Fin 3)
    (L : V →L[ℝ] ℂ) : D j (fun x => L (psi x)) q = L (fderiv ℝ psi q (sigma j)) := by
  exact congrArg (fun K : Space →L[ℝ] ℂ => K (sigma j)) (L.hasFDerivAt.comp q h.hasFDerivAt).fderiv

theorem D_mul (j : Fin 3) {f g : Space → ℂ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D j (fun y => f y * g y) x = D j f x * g x + f x * D j g x := by
  unfold D
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

theorem Dplus_mul {f g : Space → ℂ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Dplus (fun y => f y * g y) x = Dplus f x * g x + f x * Dplus g x := by
  simp only [Dplus, D_mul _ hf hg]
  ring

theorem D_germ (j : Fin 3) {f g : Space → ℂ} {x : Space} (he : f =ᶠ[𝓝 x] g) :
    D j f x = D j g x := congrArg (fun K : Space →L[ℝ] ℂ => K (sigma j)) he.fderiv_eq

theorem plus_germ {f g : Space → ℂ} {x : Space} (he : f =ᶠ[𝓝 x] g) :
    Dplus f x = Dplus g x := by simp only [Dplus, D_germ _ he]

private theorem D_const_mul (j : Fin 3) (a : ℂ) {g : Space → ℂ} {x : Space}
    (hg : DifferentiableAt ℝ g x) : D j (fun y => a * g y) x = a * D j g x := by
  unfold D
  rw [(hg.hasFDerivAt.const_mul a).fderiv]
  rfl

private theorem mixed {f : Space → ℂ} {q : Space} (hf : ContDiffAt ℝ ∞ f q) (j k : Fin 3) :
    D j (D k f) q = D k (D j f) q := by
  have hd := (hf.fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ f) q).differentiableAt (by simp)
  have eq_partial (i m : Fin 3) : D i (D m f) q = fderiv ℝ (fderiv ℝ f) q (sigma i) (sigma m) := by
    unfold D
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (sigma m) q)).fderiv]
    simp
  rw [eq_partial, eq_partial]
  exact (hf.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top)).eq _ _

/-- Two first-order equations contribute their differentiated germs to the Laplacian;
the twice-differentiated mixed terms cancel by Schwarz symmetry. -/
theorem lap_of_first {u b beta : Space → ℂ} {q : Space}
    (hu : ContDiffAt ℝ ∞ u q) (hb : DifferentiableAt ℝ b q) (hbeta : DifferentiableAt ℝ beta q)
    (ht : D 2 u =ᶠ[𝓝 q] fun y => 2 * beta y)
    (hz : Dplus u =ᶠ[𝓝 q] fun y => (2*Complex.I) * b y) :
    lap u q = 2 * (D 2 beta q + Complex.I * D 0 b q + D 1 b q) := by
  have hp (j : Fin 3) : DifferentiableAt ℝ (D j u) q :=
    ((hu.fderiv_right (by simp) : ContDiffAt ℝ ∞ (fderiv ℝ u) q).clm_apply contDiffAt_const).differentiableAt (by simp)
  have line (j : Fin 3) : D j (Dplus u) q = D j (D 0 u) q + Complex.I * D j (D 1 u) q := by
    unfold Dplus
    change fderiv ℝ (fun x => D 0 u x + Complex.I * D 1 u x) q (sigma j) = _
    rw [((hp 0).hasFDerivAt.add ((hp 1).hasFDerivAt.const_mul Complex.I)).fderiv]
    rfl
  have tv := D_germ 2 ht
  rw [D_const_mul 2 2 hbeta] at tv
  have hz0 := D_germ 0 hz
  have hz1 := D_germ 1 hz
  rw [line, D_const_mul _ _ hb] at hz0 hz1
  rw [lap, Fin.sum_univ_three, tv]
  have combine := congrArg₂ (fun a b : ℂ => a - Complex.I*b) hz0 hz1
  rw [mixed hu 1 0] at combine
  linear_combination (norm := (ring_nf; simp [Complex.I_sq])) combine

end Input1Case2Calculus
#print axioms Input1Case2Calculus.lap_of_first
