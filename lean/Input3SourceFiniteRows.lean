import Input3SourceFubini

open MeasureTheory Set KWTargetPerturbation CubeOrthogonality1160
open Input3SeparatedKernel Input3PhysicalKernel Input3SmoothPhysical Input3ModeJump
open MWLitLprimePhysicalLinearMap772
noncomputable section
namespace Input3SourceModes

noncomputable def coord (k : Fin 24) : KWFmu370.St →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (LinearMap.toContinuousLinearMap
    ((LinearMap.proj k : (Fin 24 → ℝ) →ₗ[ℝ] ℝ).comp KWXprimeU0.flat.toLinearMap))

theorem coord_apply (k : Fin 24) (v : KWFmu370.St) : coord k v = complexFlat v k := rfl

theorem coord_matrix (P : KWFmu370.St →L[ℝ] KWFmu370.St) (v : KWFmu370.St) (k : Fin 24) :
    coord k (P v) = ∑ l : Fin 24, (coord l v) * coord k (P (basisSt l)) := by
  have h := apply_eq_sum_basis P.toLinearMap v
  change P v = _ at h
  rw [h,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, Complex.real_smul]
  rfl

private theorem row_test (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) (x : Tangent)
    (S : Finset Lattice) (c : Lattice → ℂ) (d : ℂ) :
    let E := fun z : Tangent => sourceEntry i y s z k l x
    let G := fun z : Tangent => ((∑ n ∈ S, c n * phase 3 n z) - d) * E z
    IntegrableOn G Dcell ∧ (∫ z in Dcell, G z) =
      (∑ n ∈ S, c n * (phase 3 n x * coeff i y s n k l)) - d * coeff i y s 0 k l := by
  dsimp only
  let E := fun z : Tangent => sourceEntry i y s z k l x
  have hE : Continuous E := by
    dsimp only [E]
    simp_rw [sourceEntry_eq i hy hy4 hs hs4 hne]
    exact (slice_regular i hy hy4 hs hs4 hne k l).1.comp (continuous_const.sub continuous_id)
  have hI {g : Tangent → ℂ} (h : Continuous g) : IntegrableOn g Dcell := by
    change Integrable g (volume.restrict Dcell)
    rw [← cube_eq_Dcell]
    exact integrableOn_Q_of_continuous 3 h
  let f := fun (n : Lattice) (z : Tangent) => c n * (phase 3 n z * E z)
  have hf (n : Lattice) : IntegrableOn (f n) Dcell :=
    hI (continuous_const.mul ((continuous_phase 3 n).mul hE))
  have hd : IntegrableOn (fun z => d * E z) Dcell := hI (continuous_const.mul hE)
  have he (z : Tangent) : ((∑ n ∈ S, c n * phase 3 n z) - d) * sourceEntry i y s z k l x =
      (∑ n ∈ S, f n z) - d*E z := by simp only [f,E, sub_mul, Finset.sum_mul, mul_assoc]
  simp_rw [he]
  have hi := integrable_finset_sum S (fun n _ => hf n)
  refine ⟨hi.sub hd, ?_⟩
  rw [integral_sub hi hd,integral_finset_sum S (fun n _ => hf n),integral_const_mul]
  have hzero := source_character i hy hy4 hs hs4 hne k l x 0
  have h0 : (∫ z in Dcell, E z) = coeff i y s 0 k l := by simpa [E,phase] using hzero
  rw [h0]
  apply congrArg (· - d * coeff i y s 0 k l)
  apply Finset.sum_congr rfl
  intro n _
  dsimp only [f,E]
  rw [integral_const_mul,source_character i hy hy4 hs hs4 hne]

def convolution (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ)
    (h : Point → KWFmu370.St) (i : Fin 5) (y : ℝ) (x : Tangent) (k : Fin 24) (s : ℝ) : ℂ :=
  ∑ l : Fin 24, ((∑ n ∈ S, c n s l * (phase 3 n x * coeff i y s n k l)) -
    coord l (h (pt x y)) * coeff i y s 0 k l)

/-- Source coordinates on the half-open cell, with the original unexpanded output h(p)
    retained for the subtraction. No periodic representative outside the cell is required. -/
theorem slice_convolution (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ)
    (h : Point → KWFmu370.St) (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (x : Tangent) (k : Fin 24)
    (hfin : ∀ᵐ z ∂volume.restrict Dcell, ∀ l, coord l (h (pt z s)) = ∑ n ∈ S, c n s l * phase 3 n z) :
    (∫ z in Dcell, coord k (psi i h (pt x y) (pt z s))) = convolution S c h i y x k s := by
  let f := fun (l : Fin 24) (z : Tangent) => ((∑ n ∈ S, c n s l * phase 3 n z) - coord l (h (pt x y))) *
    sourceEntry i y s z k l x
  have he : (fun z => coord k (psi i h (pt x y) (pt z s))) =ᵐ[volume.restrict Dcell]
      (fun z => ∑ l : Fin 24, f l z) := by
    filter_upwards [hfin] with z hz
    rw [psi,coord_matrix]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_sub,hz l]
    rfl
  rw [integral_congr_ae he,integral_finset_sum Finset.univ (fun l _ =>
    (row_test i hy hy4 hs hs4 hne k l x S (fun n => c n s l) (coord l (h (pt x y)))).1)]
  exact Finset.sum_congr rfl fun l _ =>
    (row_test i hy hy4 hs hs4 hne k l x S (fun n => c n s l) (coord l (h (pt x y)))).2

end Input3SourceModes
