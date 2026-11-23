import A3WeakHolderEntry
import A3ActualBackgroundHolderGeometry
import A3LocalizedCoefficient
import Mathlib.Data.Finset.Max

noncomputable section
namespace KWA3OrdinaryFiniteCover
open Set Metric KWTargetPerturbation KWTargetApproximation KWA3HolderSpace
open KWA3InitialHolderData KWA3LocalizedCoefficient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem boundary_distance_le (p q : Point) :
    dist (boundaryPoint p) (boundaryPoint q) ≤ dist p q := by
  have h : boundaryPoint (p-q)=boundaryPoint p-boundaryPoint q := by
    ext i
    fin_cases i <;> rfl
  simpa only [dist_eq_norm,h] using boundaryPoint_norm_le (p-q)

/-- A finite buffered ball cover suffices for the literal height-scale pair
seminorm. The height is shortened before using any pair; no convex hull is
taken and no regularity between disconnected cover pieces is assumed. -/
theorem finite_ball_cover_holder {ι : Type*} [Fintype ι]
    (K : Set BoundaryPoint) (center : ι → BoundaryPoint) (r : ℝ) (hr : 0<r)
    (a gamma : ℝ) (f : Point → E)
    (hcover : ∀x∈K,∃i,dist x (center i)<r/2)
    (hf : ∀i,∃eta : ℝ,0<eta ∧ eta≤1 ∧
      WeightedHolderOn (heightWindow (closedBall (center i) r) eta) a gamma f) :
    ∃eta : ℝ,0<eta ∧ eta≤1 ∧ WeightedHolderOn (heightWindow K eta) a gamma f := by
  classical
  choose cap hcap hcap1 hholder using hf
  choose C hC hbound using hholder
  let caps : Finset ℝ := insert 1 (Finset.univ.image cap)
  have hcne : caps.Nonempty := by simp [caps]
  let e := caps.min' hcne
  have he : 0<e := by
    apply (Finset.lt_min'_iff caps hcne).mpr
    intro x hx
    simp only [caps,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
    rcases hx with rfl | ⟨i,rfl⟩
    · norm_num
    · exact hcap i
  have he1 : e≤1 := Finset.min'_le _ _ (by simp [caps])
  have hei (i : ι) : e≤cap i := Finset.min'_le _ _ (by simp [caps])
  let eta := min r e
  have heta : 0<eta := lt_min hr he
  have heta1 : eta≤1 := (min_le_right _ _).trans he1
  have hetar : eta≤r := min_le_left _ _
  have hetai (i : ι) : eta≤cap i := (min_le_right _ _).trans (hei i)
  let B := ∑i, C i
  have hB : 0≤B := Finset.sum_nonneg (fun i _=>hC i)
  have hiB (i : ι) : C i≤B := Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i)
  refine ⟨eta,heta,heta1,B,hB,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := hcover (boundaryPoint p) hp.1
    have hpi : p∈heightWindow (closedBall (center i) r) (cap i) :=
      ⟨(mem_closedBall.mpr (hi.le.trans (by linarith))),hp.2.1,
        hp.2.2.trans_le (hetai i)⟩
    exact ((hbound i).1 p hpi).trans (hiB i)
  · intro p hp q hq hpq
    obtain ⟨i,hi⟩ := hcover (boundaryPoint p) hp.1
    have hdist : dist (boundaryPoint q) (boundaryPoint p)<r/2 := by
      have hh : p 3<r := hp.2.2.trans_le hetar
      calc
        dist (boundaryPoint q) (boundaryPoint p) ≤ dist p q := by
          simpa only [dist_comm] using boundary_distance_le q p
        _ ≤ p 3/2 := hpq
        _ < r/2 := by linarith
    have hqi : dist (boundaryPoint q) (center i)≤r := by
      have ht := dist_triangle (boundaryPoint q) (boundaryPoint p) (center i)
      linarith
    have hpi : p∈heightWindow (closedBall (center i) r) (cap i) :=
      ⟨mem_closedBall.mpr (hi.le.trans (by linarith)),hp.2.1,
        hp.2.2.trans_le (hetai i)⟩
    have hqi' : q∈heightWindow (closedBall (center i) r) (cap i) :=
      ⟨mem_closedBall.mpr hqi,hq.2.1,hq.2.2.trans_le (hetai i)⟩
    exact ((hbound i).2 p hpi q hqi' hpq).trans
      (mul_le_mul_of_nonneg_right (hiB i)
        (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _))

/-- Compact-convex local suppliers extend to every compact subset of the
open ordinary set, including sets surrounding holes. No global Holder
premise occurs: compactness chooses finitely many actual local suppliers. -/
theorem weightedHolder_of_convex_windows (O : Set BoundaryPoint) (hO : IsOpen O)
    (a gamma : ℝ) (f : Point → E)
    (hlocal : ∀K : Set BoundaryPoint,IsCompact K → Convex ℝ K → K⊆O →
      ∃eta : ℝ,0<eta ∧ eta≤1 ∧ WeightedHolderOn (heightWindow K eta) a gamma f)
    (K : Set BoundaryPoint) (hK : IsCompact K) (hKO : K⊆O) :
    ∃eta : ℝ,0<eta ∧ eta≤1 ∧ WeightedHolderOn (heightWindow K eta) a gamma f := by
  classical
  obtain ⟨r,hr,hrO⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover
    (fun x : K=>ball x.val (r/2)) (fun _=>isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by linarith)⟩)
  let I := {x : K // x∈t}
  let center : I → BoundaryPoint := fun i=>i.val.val
  have hcover : ∀x∈K,∃i : I,dist x (center i)<r/2 := by
    intro x hx
    rcases mem_iUnion₂.mp (ht hx) with ⟨i,hi,hxi⟩
    exact ⟨⟨i,hi⟩,mem_ball.mp hxi⟩
  apply finite_ball_cover_holder K center r hr a gamma f hcover
  intro i
  apply hlocal (closedBall (center i) r) (isCompact_closedBall _ _) (convex_closedBall _ _)
  intro z hz
  exact hrO (mem_cthickening_of_dist_le z (center i) r K i.val.property
    (mem_closedBall.mp hz))

end KWA3OrdinaryFiniteCover
