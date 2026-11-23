import Input2OrdinaryPhaseRegularity142
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace Input2OrdinaryTangentialCutoff181
theorem ordinary_tangential_cutoff
  (d : KWTargetApproximation.Data)
  (K : Set (Fin 3 → ℝ)) (hK : IsCompact K)
  (hB : ∀ x ∈ K,
    0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) :
  ∃ tau : (ℝ × ℝ) → ℝ,
    ContDiff ℝ ∞ tau ∧
    HasCompactSupport tau ∧
    (∀ p : ℝ × ℝ, 0 ≤ tau p ∧ tau p ≤ 1) ∧
    tsupport tau ⊆ {p : ℝ × ℝ |
      0 < KWTargetApproximation.boundaryModulus d ![0, p.1, p.2]} ∧
    (∀ x ∈ K,
      (fun z : Fin 3 → ℝ => tau (z 0, z 1)) =ᶠ[𝓝 x]
        (fun _ : Fin 3 → ℝ => (1 : ℝ))) := by
  open scoped Manifold in
  let proj : (Fin 3 → ℝ) → ℝ × ℝ := fun x => (x 0, x 1)
  have hproj_cont : Continuous proj :=
    (continuous_apply (0 : Fin 3)).prodMk (continuous_apply (1 : Fin 3))
  let P : Set (ℝ × ℝ) := proj '' K
  have hP : IsCompact P := hK.image hproj_cont
  let B2 : (ℝ × ℝ) → ℝ := fun p =>
    KWTargetApproximation.boundaryModulus d ![0, p.1, p.2]
  have hB2_eq : B2 = fun p : ℝ × ℝ =>
      Real.sqrt ((p.1 ^ 2 - p.2 ^ 2 - d.a ^ 2) ^ 2 + (2 * p.1 * p.2) ^ 2) := by
    funext p
    exact Input2OrdinaryPhaseRegularity142.B_spatial d ![p.1, p.2, 0]
  have hB2_cont : Continuous B2 := by
    rw [hB2_eq]
    have hpr : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2 - d.a ^ 2) :=
      ((continuous_fst.pow 2).sub (continuous_snd.pow 2)).sub continuous_const
    have hpi : Continuous (fun p : ℝ × ℝ => 2 * p.1 * p.2) :=
      (continuous_const.mul continuous_fst).mul continuous_snd
    exact ((hpr.pow 2).add (hpi.pow 2)).sqrt
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ |
    0 < KWTargetApproximation.boundaryModulus d ![0, p.1, p.2]}
  have hU_open : IsOpen U := isOpen_lt continuous_const hB2_cont
  have hPU : P ⊆ U := by
    rintro p ⟨x, hxK, rfl⟩
    exact hB x hxK
  obtain ⟨C, hC_comp, hPC_int, hCU⟩ := exists_compact_between hP hU_open hPU
  obtain ⟨L, hL_comp, hPL_int, hLC_int⟩ :=
    exists_compact_between hP isOpen_interior hPC_int
  have hdisj : Disjoint (interior C)ᶜ L :=
    Set.disjoint_left.mpr (fun p hpC hpL => hpC (hLC_int hpL))
  obtain ⟨f, hf0, hf1, hfIcc⟩ :=
    exists_smooth_zero_one_of_isClosed 𝓘(ℝ, ℝ × ℝ)
      isOpen_interior.isClosed_compl hL_comp.isClosed hdisj
  let tau : (ℝ × ℝ) → ℝ := f
  have hsupp_sub : Function.support tau ⊆ C := by
    intro p hp
    by_contra hpC
    have h0 : tau p = 0 := hf0 (fun hp_int => hpC (interior_subset hp_int))
    exact hp h0
  have htsupp_C : tsupport tau ⊆ C :=
    closure_minimal hsupp_sub hC_comp.isClosed
  refine ⟨tau, f.contMDiff.contDiff,
    IsCompact.of_isClosed_subset hC_comp (isClosed_tsupport tau) htsupp_C,
    fun p => hfIcc p, htsupp_C.trans hCU, ?_⟩
  intro x hxK
  have hxP : proj x ∈ interior L := hPL_int (mem_image_of_mem proj hxK)
  have hnhds : proj ⁻¹' (interior L) ∈ 𝓝 x :=
    (isOpen_interior.preimage hproj_cont).mem_nhds hxP
  exact eventually_of_mem hnhds (fun z hz => hf1 (interior_subset hz))
end Input2OrdinaryTangentialCutoff181
