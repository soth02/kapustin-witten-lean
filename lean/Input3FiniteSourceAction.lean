import Input3FibreMass
import Input3GlobalSourceAction
import Input3SourceModalFubini

open KWTargetPerturbation GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump
open Input3PhysicalKernel Input3SourceCutoffs Input3SourceModes Input3PhysicalMass
open MeasureTheory Set CubeOrthogonality1160
open scoped Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option autoImplicit false
noncomputable section
namespace Input3FiniteSourceAction

def apply_vector (v : KWFmu370.St) (k : Fin 24) : M24 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (⟨⟨fun X => (X *ᵥ complexFlat v) k,
    fun X Y => by simp only [Matrix.add_mulVec,Pi.add_apply]⟩,
    fun r X => by simp only [Matrix.smul_mulVec_assoc,Pi.smul_apply,RingHom.id_apply]⟩ : M24 →ₗ[ℝ] ℂ)

def raw (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ) (i : Fin 5)
    (y : ℝ) (x : Tangent) (k : Fin 24) (s : ℝ) : ℂ :=
  ((s⁻¹ : ℝ):ℂ) * ∑ n ∈ S, phase 3 n x * (coeff i y s n *ᵥ c n s) k

def zero_term (i : Fin 5) (y : ℝ) (k : Fin 24) (v : KWFmu370.St) (s : ℝ) : ℂ :=
  apply_vector v k (s⁻¹ • coeff i y s 0)

theorem raw_split (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ)
    (h : Point → KWFmu370.St) (i : Fin 5) (y : ℝ) (x : Tangent) (k : Fin 24) (s : ℝ) :
    raw S c i y x k s = ((s⁻¹:ℝ):ℂ) * convolution S c h i y x k s +
      zero_term i y k (h (pt x y)) s := by
  simp only [raw,Input3SourceModes.convolution,Finset.sum_sub_distrib,mul_sub]
  change _ = _ - _ + ((s⁻¹ • coeff i y s 0) *ᵥ complexFlat (h (pt x y))) k
  rw [Matrix.smul_mulVec_assoc,Pi.smul_apply,Complex.real_smul]
  simp only [Matrix.mulVec, dotProduct,coord_apply]
  simp_rw [mul_comm (complexFlat (h (pt x y)) _) (coeff i y s 0 k _), sub_add_cancel]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by ring)

theorem term_mass (i : Fin 5) (y : ℝ) (hy : 0 < y) (hy4 : y < 4) (x : Tangent) (k : Fin 24) (v : KWFmu370.St) :
    IntegrableOn (zero_term i y k v) (Ioo 0 4) ∧
    coord k (mass i (pt x y) v) = (if i=4 then coord k v else 0) + ∫ s in Ioo (0:ℝ) 4, zero_term i y k v s := by
  let L := apply_vector v k
  obtain ⟨hI,hV⟩ := all_mass i hy hy4
  have ho := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤4)).1 hI
  refine ⟨L.integrable_comp ho,?_⟩
  have hv := congrArg L hV.symm
  rw [map_add,← L.intervalIntegral_comp_comm hI,intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo] at hv
  have hh : L (if i=4 then 1 else 0) = (if i=4 then coord k v else 0) := by
    by_cases hi : i=4 <;> simp [hi,L,apply_vector,coord_apply]
  rw [hh] at hv
  exact (congrFun (coordinates i (pt x y) v) k).trans hv

/-- On finite positive-character data, the original 920 mass-plus-subtraction action
is an ordinary sum of the corrected modes. The local identity occurs only in the normal row. -/
theorem finite_action (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ) (h : Point → KWFmu370.St)
    (hc : ContinuousOn h KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 h) {C : ℝ}
    (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C h) (i : Fin 5) (x : Tangent) (y : ℝ)
    (hp : pt x y ∈ KWMW268.Q0box 0) (k : Fin 24)
    (hfin : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), ∀ᵐ z ∂volume.restrict Dcell,
       ∀ l, coord l (h (pt z s)) = ∑ n ∈ S, c n s l * phase 3 n z) :
    IntegrableOn (raw S c i y x k) (Ioo 0 4) ∧
    coord k (action i h (pt x y)) = (if i=4 then coord k (h (pt x y)) else 0) +
      ∫ s in Ioo (0:ℝ) 4, raw S c i y x k s := by
  have H := Input3GlobalSource.psi_integrable i h hc hP hC hR hp
  have hs := (pt_slab x y).1 (show pt x y ∈ KWMW272.Slab from hp.2)
  obtain ⟨hI,hE⟩ := modal_fubini S c h i hs.1 hs.2 x k H hfin
  obtain ⟨hZ,hM⟩ := term_mass i y hs.1 hs.2 x k (h (pt x y))
  have E := funext (raw_split S c h i y x k)
  rw [E]
  refine ⟨hI.add hZ,?_⟩
  rw [action,map_add,hM,hE,integral_add hI hZ]
  abel

end Input3FiniteSourceAction
