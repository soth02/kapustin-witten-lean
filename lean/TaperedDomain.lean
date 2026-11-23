import BoundaryLimitComparison

/-! Actual bounded tapered domains in the scalar half-space. The defining
planar radius is Euclidean, despite the product norm on the coordinate type.
The frontier classification includes the bottom rim of the taper. -/
noncomputable section
namespace KWTaperedDomain
open KWCoordinateLaplacian Set

def ell (r x0 w0 : ℝ) (p : Point) : ℝ :=
  (r^2-(p.1-x0)^2-(p.2.1-w0)^2)/(2*r)

def domain (r x0 w0 c : ℝ) : Set Point :=
  {p | 0 < ell r x0 w0 p ∧ 0 < p.2.2 ∧ p.2.2 < c*ell r x0 w0 p}

theorem ell_continuous (r x0 w0 : ℝ) : Continuous (ell r x0 w0) := by
  unfold ell
  fun_prop

theorem ell_geometry (r x0 w0 : ℝ) (p : Point) (hr : 0 < r)
    (he : 0 < ell r x0 w0 p) :
    (p.1-x0)^2+(p.2.1-w0)^2 < r^2 ∧ ell r x0 w0 p ≤ r/2 := by
  have hden : 0 < 2*r := by positivity
  have hnum : 0 < r^2-(p.1-x0)^2-(p.2.1-w0)^2 :=
    (div_pos_iff_of_pos_right hden).mp he
  refine ⟨by linarith,?_⟩
  unfold ell
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg (p.1-x0),sq_nonneg (p.2.1-w0)]

theorem isOpen_domain (r x0 w0 c : ℝ) : IsOpen (domain r x0 w0 c) := by
  exact (isOpen_lt continuous_const (ell_continuous r x0 w0)).inter
    ((isOpen_lt continuous_const continuous_snd.snd).inter
      (isOpen_lt continuous_snd.snd (continuous_const.mul (ell_continuous r x0 w0))))

theorem bounded_domain (r x0 w0 c : ℝ) (hr : 0 < r) (hc : 0 < c) :
    Bornology.IsBounded (domain r x0 w0 c) := by
  apply (isCompact_Icc : IsCompact (Icc (x0-r,w0-r,(0:ℝ))
    (x0+r,w0+r,c*r))).isBounded.subset
  intro p hp
  have hg := ell_geometry r x0 w0 p hr hp.1
  have hx : -r < p.1-x0 ∧ p.1-x0 < r := by
    constructor <;> nlinarith [sq_nonneg (p.2.1-w0)]
  have hw : -r < p.2.1-w0 ∧ p.2.1-w0 < r := by
    constructor <;> nlinarith [sq_nonneg (p.1-x0)]
  have hy := mul_le_mul_of_nonneg_left hg.2 hc.le
  exact ⟨⟨by dsimp; linarith,by dsimp; linarith,hp.2.1.le⟩,
    ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; nlinarith [hp.2.2]⟩⟩

theorem closure_subset (r x0 w0 c : ℝ) :
    closure (domain r x0 w0 c) ⊆
      {p | 0 ≤ ell r x0 w0 p ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ c*ell r x0 w0 p} := by
  apply closure_minimal
  · intro p hp
    exact ⟨hp.1.le,hp.2.1.le,hp.2.2.le⟩
  · exact (isClosed_le continuous_const (ell_continuous r x0 w0)).inter
      ((isClosed_le continuous_const continuous_snd.snd).inter
        (isClosed_le continuous_snd.snd (continuous_const.mul (ell_continuous r x0 w0))))

/-- No missing boundary case at the cusp: height zero includes ell=0. -/
theorem frontier_cases (r x0 w0 c : ℝ) (hc : 0 < c) (p : Point)
    (hp : p ∈ frontier (domain r x0 w0 c)) :
    (p.2.2=0 ∧ 0≤ell r x0 w0 p) ∨
      (0<p.2.2 ∧ 0<ell r x0 w0 p ∧ p.2.2=c*ell r x0 w0 p) := by
  classical
  have hcl := closure_subset r x0 w0 c hp.1
  by_cases hy : p.2.2=0
  · exact Or.inl ⟨hy,hcl.1⟩
  · have hpos : 0<p.2.2 := lt_of_le_of_ne hcl.2.1 (Ne.symm hy)
    have hell : 0<ell r x0 w0 p := by nlinarith [hcl.2.2]
    have hge : c*ell r x0 w0 p ≤ p.2.2 := by
      apply le_of_not_gt
      intro hlt
      apply hp.2
      rw [(isOpen_domain r x0 w0 c).interior_eq]
      exact ⟨hell,hpos,hlt⟩
    exact Or.inr ⟨hpos,hell,le_antisymm hcl.2.2 hge⟩

theorem center_height (r x0 w0 y : ℝ) (hr : r≠0) :
    ell r x0 w0 (x0,w0,y) = r/2 := by
  simp only [ell,sub_self,zero_pow (by decide : 2≠0),sub_zero]
  field_simp
  ring

end KWTaperedDomain
