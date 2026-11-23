import ISpecOmegaExtend726
import Mathlib.Topology.Sequences
set_option autoImplicit false
noncomputable section
namespace KWKerRealISpecInjective726
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealDomain722
open KWKerRealISpecHilbert722
open Filter Set
open scoped Topology
open scoped InnerProductSpace RealInnerProductSpace

theorem diagonalAd_skew (a : Space) (v w : V) :
    ⟪diagonalAd a v,w⟫_ℝ = -⟪v,diagonalAd a w⟫_ℝ := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
    diagonalAd, taubesBracket]
  <;> ring

theorem covariant_pairing_derivative (xi eta : Core) (p : Sphere) (i : Fin 3) :
    fderiv ℝ (fun q => ⟪ambientExtension xi q,ambientExtension eta q⟫_ℝ)
      p.val (tangentProjection p (sigma i)) =
        ⟪nablaS xi p i,eta.val p⟫_ℝ + ⟪xi.val p,nablaS eta p i⟫_ℝ := by
  rw [fderiv_inner_apply ℝ
    ((ambientExtension_smooth xi).differentiable (by simp) p.val)
    ((ambientExtension_smooth eta).differentiable (by simp) p.val)]
  simp only [ambientExtension_restrict, nablaS, inner_add_left, inner_add_right,
    diagonalAd_skew]
  ring

theorem coreJet_derivative (xi : Core) (i : Fin 3) :
    KWKerRealISpec721.coreJet xi i.succ = KWKerRealISpec721.derivativeL2 xi i := by
  fin_cases i <;> rfl

/-- Assembly only: the analytic integration-by-parts/density proof of the
fixed JetClosable proposition is still required. No new analytic premise. -/
theorem eq_zero_of_jetClosable (h : JetClosable) (z : HS) (hz : iS z = 0) : z = 0 := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (coreEmbed_dense z)
  let s : ℕ → Core := fun n => Classical.choose (hu n)
  have hs (n : ℕ) : coreEmbed (s n) = u n := Classical.choose_spec (hu n)
  have ht' : Tendsto (fun n => coreEmbed (s n)) atTop (𝓝 z) := by
    convert ht using 1
    funext n
    exact hs n
  have hj := (continuous_subtype_val.tendsto z).comp ht'
  have hm : Tendsto (fun n => coreL2 (s n)) atTop (𝓝 (iS z)) := by
    have hp := ((show Jets →L[ℝ] LS from
      PiLp.proj 2 (fun _ : Fin 4 => LS) 0).continuous.tendsto z.val).comp hj
    exact hp
  have hd (i : Fin 3) : Tendsto (fun n => KWKerRealISpec721.derivativeL2 (s n) i)
      atTop (𝓝 (z.val i.succ)) := by
    have hp := ((show Jets →L[ℝ] LS from
      PiLp.proj 2 (fun _ : Fin 4 => LS) i.succ).continuous.tendsto z.val).comp hj
    change Tendsto (fun n => KWKerRealISpec721.coreJet (s n) i.succ) atTop _ at hp
    simpa only [coreJet_derivative] using hp
  rw [hz] at hm
  have hg := h s (fun i => z.val i.succ) hm hd
  apply Subtype.ext
  apply PiLp.ext
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hz
  · exact congrFun hg i

theorem inclusionInjective_of_jetClosable (h : JetClosable) : InclusionInjective := by
  intro x y he
  have hz : iS (x-y) = 0 := by rw [map_sub, he, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_jetClosable h (x-y) hz)

end KWKerRealISpecInjective726
