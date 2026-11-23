import FermiCoreFiniteSource
import ApproximationSpatialSupport

/-! Exact coverage of the low-height domain by the two physical core images
and one fixed compact ordinary reference region. The core interfaces belong
to the ordinary region. No relation between Y and the thin-collar width is
added to ValidData; the remaining positive-height slab is kept explicitly. -/
noncomputable section
namespace KWOrdinaryTransitionRegion
open KWTargetPerturbation KWTargetApproximation KWTargetBentSupport
open KWTargetFermiCoreGeometry KWTargetFermiCoreFiniteSource
open KWTargetOrdinaryBound KWTargetBoundary Set

def ordinaryRegion (d : Data) : Set BoundaryPoint :=
  {q | q∈window d ∧ q∉core d 0 ∧ q∉core d 1}

def ordinaryLowRegion (d : Data) : Set Point :=
  {p | boundaryPoint p∈ordinaryRegion d ∧ p∈halfSpace ∧ p 3<d.Y}

def thinHeight (d : Data) (c : ℝ) : ℝ := min d.Y (c*d.r1)/2

theorem ordinary_compact (d : Data) (hd : ValidData d) :
    IsCompact (ordinaryRegion d) := by
  exact (window_compact d hd).inter_right
    ((core_open d 0).isClosed_compl.inter (core_open d 1).isClosed_compl)

private theorem planar_lower (d : Data) (hd : ValidData d) (j : Fin 2)
    (q : BoundaryPoint) (hq : q∉core d j) : d.r1≤planarDistance d j q := by
  have hr : 0<d.r1 := hd.2.1
  have hs : d.r1^2≤(q 1-center d j)^2+(q 2)^2 := le_of_not_gt hq
  have hd0 : 0≤planarDistance d j q := Real.sqrt_nonneg _
  have hsq : (planarDistance d j q)^2=(q 1-center d j)^2+(q 2)^2 :=
    Real.sq_sqrt (by positivity)
  nlinarith

theorem root_distance_lower (d : Data) (hd : ValidData d)
    (q : BoundaryPoint) (hq : q∈ordinaryRegion d) : d.r1≤rootDistance d q :=
  le_min (planar_lower d hd 0 q hq.2.1) (planar_lower d hd 1 q hq.2.2)

theorem ordinary_region_off_roots (d : Data) (hd : ValidData d) :
    ordinaryRegion d ⊆ ordinaryBoundary d := by
  intro q hq
  change 0<boundaryModulus d q
  rw [modulus_product]
  exact mul_pos (hd.2.1.trans_le (planar_lower d hd 0 q hq.2.1))
    (hd.2.1.trans_le (planar_lower d hd 1 q hq.2.2))

theorem thin_height_bounds (d : Data) (hd : ValidData d) (c : ℝ) (hc : 0<c) :
    0<thinHeight d c ∧ thinHeight d c<d.Y ∧ thinHeight d c<c*d.r1 := by
  have hY : 0<d.Y := hd.2.2.2.2.1
  have hr : 0<d.r1 := hd.2.1
  have hm : 0<min d.Y (c*d.r1) := lt_min hY (mul_pos hc hr)
  have h1 := min_le_left d.Y (c*d.r1)
  have h2 := min_le_right d.Y (c*d.r1)
  dsimp [thinHeight]
  constructor
  · positivity
  constructor <;> linarith

/-- The thin alternative satisfies the supplied scalar-jet collar. The other
alternative is an actual positive-height slab and is not silently discarded. -/
theorem low_height_split (d : Data) (hd : ValidData d) (c : ℝ) (hc : 0<c)
    (q : BoundaryPoint) (hq : q∈ordinaryRegion d) (y : ℝ)
    (hy : 0<y) (hY : y<d.Y) :
    (0<y ∧ y<thinHeight d c ∧ y<c*rootDistance d q) ∨
      (thinHeight d c≤y ∧ y<d.Y) := by
  by_cases ht : y<thinHeight d c
  · left
    exact ⟨hy,ht,(ht.trans (thin_height_bounds d hd c hc).2.2).trans_le
      (mul_le_mul_of_nonneg_left (root_distance_lower d hd q hq) hc.le)⟩
  · exact Or.inr ⟨le_of_not_gt ht,hY⟩

private theorem collar_identity_outside (d : Data) (hd : ValidData d)
    (s : Amplitude) (p : Point) (hp : boundaryPoint p∉window d) :
    collarMap d s p=p := by
  have hpsi := sub_eq_zero.mp (displacement_zero_outside d hd s (boundaryPoint p) hp)
  simp only [collarMap,hpsi]
  ext i
  fin_cases i <;> rfl

/-- Bijectivity and literal identity outside the fixed window imply exact
window preservation. No enlargement depending on the bend is required. -/
theorem collar_window_iff (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point) :
    boundaryPoint (collarMap d s p)∈window d ↔ boundaryPoint p∈window d := by
  constructor
  · intro h
    by_contra hp
    rw [collar_identity_outside d hd s p hp] at h
    exact hp h
  · intro hp
    by_contra h
    have he := collar_identity_outside d hd s (collarMap d s p) h
    have hi : collarMap d s p=p := hg.1.injective he
    rw [hi] at h
    exact h hp

/-- Exact coverage in physical coordinates, using the same actual image
regions as the previously proved full-core integral theorem. -/
theorem physical_low_cover (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (P : Point) (hw : boundaryPoint P∈window d)
    (hy : P∈halfSpace) (hY : P 3<d.Y) :
    P∈collarMap d s '' coreRegion d 0 ∨
      P∈collarMap d s '' coreRegion d 1 ∨
      P∈collarMap d s '' ordinaryLowRegion d := by
  let p := Function.invFun (collarMap d s) P
  have he : collarMap d s p=P := Function.rightInverse_invFun hg.1.surjective P
  have hheight : p 3=P 3 := by
    calc
      p 3=collarMap d s p 3 := (collarMap_height d s p).symm
      _=P 3 := congrFun he 3
  have hpw : boundaryPoint p∈window d := (collar_window_iff d hd s hg p).mp (he ▸ hw)
  have hph : p∈halfSpace := by change 0<p 3; rw [hheight]; exact hy
  have hpy : p 3<d.Y := hheight ▸ hY
  by_cases h0 : boundaryPoint p∈core d 0
  · exact Or.inl ⟨p,⟨h0,hph,hpy⟩,he⟩
  by_cases h1 : boundaryPoint p∈core d 1
  · exact Or.inr (Or.inl ⟨p,⟨h1,hph,hpy⟩,he⟩)
  · exact Or.inr (Or.inr ⟨p,⟨⟨hpw,h0,h1⟩,hph,hpy⟩,he⟩)

end KWOrdinaryTransitionRegion
