import Input3MaskedGreenEntry
open Set Filter MeasureTheory CubeOrthogonality1160 Input3AllPeriodSeparation
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel
open Input3OriginalProjectors (band)
open scoped Matrix Topology
set_option autoImplicit false
noncomputable section
namespace Input3MaskedGreen

def physical (S : Finset Label) (m : Label→ℂ) (B : Label→M24) (G : Point→St)
    (y : ℝ) (x : Space) (i : Fin 24) (p : Point) : ℂ :=
  (symbolMatrix S m (fun n => B n*coeff 0 y (p 3) n) (x-fun j => p j.castSucc)).mulVec (packed (G p)) i

theorem entry_product (n : Label) {G : Point→St} (hi : IntegrableOn G (Q0box 0))
    {y : ℝ} (hy : y∈band) (x : Space) (a j : Fin 24) :
    IntegrableOn (fun p : Point => (ephase (x-fun k : Fin 3 => p k.castSucc) n*coeff 0 y (p 3) n a j)*
      packed (G p) j) (Q0box 0) := by
  let h := fun p : Point => ephase (x-fun k : Fin 3 => p k.castSucc) n
  have hc : Continuous h := by
    simp only [h,phase_eq]
    exact (continuous_phase 3 n).comp (continuous_const.sub (continuous_pi (fun k => continuous_apply k.castSucc)))
  have hI : IntegrableOn (fun p => packed (G p) j) (Q0box 0) := by
    simpa only [packMap_apply] using (packMap j).integrable_comp hi
  obtain ⟨D,hD⟩ := coeff_bound n hy a j
  apply (hI.norm.const_mul D).mono' ((hc.aestronglyMeasurable.mul (coeff_meas n y a j)).mul hI.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) (KWMW268Seam.Q0box_open 0).measurableSet] with p hp
  change ‖(ephase (x-fun k : Fin 3 => p k.castSucc) n*coeff 0 y (p 3) n a j)*packed (G p) j‖≤D*‖packed (G p) j‖
  simp only [norm_mul,Input3SeparatedKernel.phase_norm,one_mul]
  exact mul_le_mul_of_nonneg_right (hD (p 3) hp.2) (norm_nonneg _)

theorem joint_integrable (S : Finset Label) (m : Label→ℂ) (B : Label→M24) {G : Point→St}
    (hi : IntegrableOn G (Q0box 0)) {y : ℝ} (hy : y∈band) (x : Space) (i : Fin 24) :
    IntegrableOn (physical S m B G y x i) (Q0box 0) := by
  let u := fun (j : Fin 24) (n : Label) (a : Fin 24) (p : Point) =>
    (m n*(1/216:ℂ)*B n i a)*((ephase (x-fun k : Fin 3 => p k.castSucc) n*coeff 0 y (p 3) n a j)*packed (G p) j)
  have h (j : Fin 24) (n : Label) (a : Fin 24) : IntegrableOn (u j n a) (Q0box 0) :=
    (entry_product n hi hy x a j).const_mul _
  have he : physical S m B G y x i=(fun p => ∑ j : Fin 24, ∑ n∈S, ∑ a : Fin 24,u j n a p) := by
    funext p
    unfold physical symbolMatrix Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,u]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  apply integrable_finset_sum Finset.univ
  intro j _
  apply integrable_finset_sum S
  intro n _
  exact integrable_finset_sum Finset.univ (fun a _ => h j n a)

end Input3MaskedGreen
