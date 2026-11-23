import Input2KnotOriginalAngularGraph
import Input2HDenseDischarge612
import Input2TauDeriv578
import Input2LogCutoffFlat578
import Band
import Input2TangentialBound572
import Input2CutoffCommutator571
open Input2KnotRecovery Input2PolarTensorCore946 Input2PolarNullTransport925 KWSzaHtail258 MeasureTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Input2NorthBandDensity

def bandRep (w : Ang) : Prop :=
  ∃ f : Euc3→CValue, (ContDiff ℝ ∞ f ∧ tsupport (fun n : Sphere3=>f (n:Euc3))⊆
      {n : Sphere3|0<(n:Euc3) 2 ∧ (n:Euc3) 2<1}) ∧
    ∃ hi : MemLp (fun n : Sphere3=>f (n:Euc3)) 2 sigma, hi.toLp _=w

noncomputable def bandCore : Submodule ℂ Ang where
  carrier := {w | bandRep w}
  zero_mem' := by
    refine ⟨0,⟨contDiff_zero_fun,?_⟩,Input2AngularCoreSubmodule336.smooth_restriction_memLp 0 contDiff_zero_fun,MemLp.toLp_zero _⟩
    rw [show (fun n : Sphere3=>(0:Euc3→CValue) (n:Euc3))=0 from rfl]
    simp [tsupport]
  add_mem' := by
    rintro x y ⟨f,⟨hf,hfS⟩,hfi,rfl⟩ ⟨g,⟨hg,hgS⟩,hgi,rfl⟩
    exact ⟨f+g,⟨hf.add hg,tsupport_add.trans (union_subset hfS hgS)⟩,hfi.add hgi,MemLp.toLp_add hfi hgi⟩
  smul_mem' := by
    rintro c x ⟨f,⟨hf,hS⟩,hi,rfl⟩
    exact ⟨c • f,⟨hf.const_smul c,(tsupport_smul_subset_right (fun _ : Sphere3=>c) (fun n:Sphere3=>f (n:Euc3))).trans hS⟩,hi.const_smul c,MemLp.toLp_const_smul c hi⟩

theorem bandCore_law (w : Ang) : w∈bandCore ↔ bandRep w := Iff.rfl

/-- The exact graph approximation in 565, for the original represented operator and the band submodule. -/
theorem graph_dense (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C) (hC : domainLaw C) (hB : actionLaw C B)
    (C0 : Submodule ℂ Ang) (h0 : ∀ x : Ang,x∈C0 ↔ bandRep x)
    (u : C) (ε : ℝ) (he : 0<ε) : ∃ (w : Ang) (_ : w∈C0) (hw : w∈C), ‖w-(u:Ang)‖<ε ∧ ‖(B ⟨w,hw⟩:Ang)-(B u:Ang)‖<ε := by
  let χ := fun (j:ℕ) (x:Euc3) => Real.smoothTransition
      ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
      Real.smoothTransition (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1)
  obtain ⟨⟨A,_,hA⟩,_,h1⟩ := Input2TauDeriv578.tau_deriv
  exact Input2HDenseDischarge612.hdense_literal_four C hC B hB C0 h0 χ (fun _ _=>rfl)
    A hA h1 (Input2LogCutoffFlat578.log_cutoff_flat χ (fun _ _=>rfl)) Input2InvBand578.inv_band_1d
    Input2TangentialBound572.tangentialC_norm_le Input2CutoffCommutator571.cutoff_commutator u ε he

theorem represented_density : ∃ (C : Submodule ℂ Ang) (B : C→ₗ[ℂ]C), domainLaw C ∧ actionLaw C B ∧
    ∀ (u : C) (ε : ℝ),0<ε→∃ (w : Ang) (_ : w∈bandCore) (hw : w∈C), ‖w-(u:Ang)‖<ε ∧ ‖(B ⟨w,hw⟩:Ang)-(B u:Ang)‖<ε := by
  obtain ⟨C,B,hC,hB⟩ := original_graph_exists
  exact ⟨C,B,hC,hB,graph_dense C B hC hB bandCore bandCore_law⟩

end Input2NorthBandDensity
