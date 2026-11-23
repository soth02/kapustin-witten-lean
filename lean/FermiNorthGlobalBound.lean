import FermiNorthCoreBounds
import FermiProfileContinuity

/-! Extend the proved near-root north estimate to a bounded north region.
The remaining region lies in a compact coordinate box with a strictly
positive lower height. Its profile bound follows from actual continuity;
no remainder estimate is supplied as an assumption. -/
noncomputable section
namespace KWTargetFermiNorthGlobalBound
open KWTargetPerturbation KWTargetApproximation KWTargetScalarImport
open KWTargetFermiResidualProfile KWTargetFermiNorthCoreBounds
open KWTargetFermiProfileContinuity Set

private def remainderBox (d : Data) (j : Fin 2) (l u eta A L : ℝ) : Set Point :=
  Icc ![l,center d j-L,-L,eta/A] ![u,center d j+L,L,L]

private theorem box_in_halfspace (d : Data) (j : Fin 2) (l u eta A L : ℝ)
    (heta : 0<eta) (hA : 0<A) : remainderBox d j l u eta A L⊆halfSpace := by
  intro p hp
  have hh := hp.1 3
  change eta/A≤p 3 at hh
  exact (div_pos heta hA).trans_le hh

private theorem remainder_mem_box (d : Data) (j : Fin 2) (l u eta A L : ℝ)
    (hA : 0<A) (hL : 0<L) (p : Point) (hp : p∈halfSpace)
    (ht : p 0∈Icc l u) (heta : eta≤distance d j p)
    (hcap : distance d j p≤L) (hnorth : distance d j p≤A*p 3) :
    p∈remainderBox d j l u eta A L := by
  have hy : 0<p 3 := hp
  have hR : 0<distance d j p := by unfold distance; positivity
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
    Real.sq_sqrt (by positivity)
  have hsq : (distance d j p)^2≤L^2 := (sq_le_sq₀ hR.le hL.le).mpr hcap
  have hx : center d j-L≤p 1 ∧ p 1≤center d j+L := by
    constructor <;> nlinarith [sq_nonneg (p 2),sq_nonneg (p 3)]
  have hw : -L≤p 2 ∧ p 2≤L := by
    constructor <;> nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 3)]
  have hyL : p 3≤L := by nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)]
  have hyeta : eta/A≤p 3 := (div_le_iff₀ hA).mpr (by
    nlinarith [heta.trans hnorth])
  constructor <;> intro i <;> fin_cases i <;>
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  all_goals first
    | exact ht.1
    | exact ht.2
    | exact hx.1
    | exact hx.2
    | exact hw.1
    | exact hw.2
    | exact hyeta
    | exact hyL

/-- Uniform C/R bound on a bounded-time, bounded-radius north region.
The constant is chosen before every point and component. The near-root
estimate comes from I0; the remainder bound is derived by compactness. -/
theorem north_bounded_profile (d : Data) (ha : 0<d.a) (hI0 : I0 d)
    (j : Fin 2) (l u : ℝ) (hlu : l≤u) (A : ℝ) (hA : 0<A)
    (L : ℝ) (hL : 0<L) :
    ∃ C : ℝ, 0≤C ∧ ∀ p : Point, p∈halfSpace → p 0∈Icc l u →
      distance d j p≤L → distance d j p≤A*p 3 →
        ∀ row : Fin 7, ∀ k : Fin 3, |profile d p row k|≤C/distance d j p := by
  obtain ⟨C0,hC0,eta,heta,hnear⟩ := north_profile_bound d ha hI0 j l u hlu A hA
  have hK : IsCompact (remainderBox d j l u eta A L) := isCompact_Icc
  have hc : ContinuousOn (profile d) (remainderBox d j l u eta A L) :=
    (profile_continuousOn d hI0.smooth).mono (box_in_halfspace d j l u eta A L heta hA)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  let M := max B 0
  have hM : 0≤M := le_max_right _ _
  refine ⟨C0+M*L,by positivity,?_⟩
  intro p hp ht hcap hnorth row k
  have hy : 0<p 3 := hp
  have hR : 0<distance d j p := by unfold distance; positivity
  by_cases hsmall : distance d j p<eta
  · exact (hnear p hp ht hsmall hnorth row k).trans
      (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hM hL.le]) hR.le)
  · have hmem := remainder_mem_box d j l u eta A L hA hL p hp ht
      (le_of_not_gt hsmall) hcap hnorth
    have hcomponent : |profile d p row k|≤‖profile d p‖ := by
      simpa [Real.norm_eq_abs] using
        (norm_le_pi_norm (profile d p row) k).trans (norm_le_pi_norm (profile d p) row)
    have hbound : |profile d p row k|≤M :=
      hcomponent.trans ((hB p hmem).trans (le_max_left _ _))
    apply hbound.trans
    apply (le_div_iff₀ hR).mpr
    nlinarith [mul_le_mul_of_nonneg_left hcap hM]

end KWTargetFermiNorthGlobalBound
