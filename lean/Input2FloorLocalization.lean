import Input2PhysicalShift
import Input2AdjointGraphExhaustion
import Input2InteriorGraphApproximation067

open KWTargetApproximation KWMinimumTarget KWHx644 KWSzaHtail258 KWSeamm280
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
noncomputable section
set_option autoImplicit false
namespace Input2ActualDomain

theorem away_floor_graph (d : Data) (h : ScalarSmooth d) (u : (core d h).adjoint.domain)
    {a : ℝ} (ha : 0<a) (hsep : ∀ᵐ x ∂muX, x 2<a → ((u:E):X3→CValue) x=0) :
    ((u:E),(core d h).adjoint u)∈(core d h).graph.topologicalClosure := by
  obtain ⟨χ,hχ,h01,⟨C,hC⟩,h1,h0⟩ := KWCutoff366.cutoff_family
  have hC0 : 0≤C := (abs_nonneg _).trans (by simpa using hC 0 0 0)
  have hb (n : ℕ) : ∃ B : ℝ, ∀ x, |χ n x|≤B ∧ ∀ j : Fin 3, |fderiv ℝ (χ n) x (Pi.single j 1)|≤B := by
    refine ⟨max 1 C,fun x => ⟨?_,fun j => ?_⟩⟩
    · rw [abs_of_nonneg (h01 n x).1];exact (h01 n x).2.trans (le_max_left ..)
    · exact (hC n x j).trans ((div_le_self hC0 (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)≤(n:ℝ)+1)).trans (le_max_right ..))
  choose v hv hg using fun n => KWCommDomain371.comm_domain d h (χ n) (hχ n) (hb n) u
  have hgph (n : ℕ) : ((v n:E),(core d h).adjoint (v n))∈(core d h).graph.topologicalClosure := by
    let R := 2*((n:ℝ)+1)
    let K := Metric.closedBall (0:X3) R ∩ {x : X3 | a≤x 2}
    have hk : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_apply _))
    have hp : K⊆{x : X3 | 0<x 2} := fun x hx => ha.trans_le hx.2
    apply (Input2InteriorGraphApproximation067.compact_interior_graph_approximation d h (v n) K hk hp ?_).2
    filter_upwards [hv n,hsep] with x he hx
    intro nx
    rw [he]
    by_cases hR : x∈Metric.closedBall (0:X3) R
    · have hn : x 2<a := lt_of_not_ge (fun e => nx ⟨hR,e⟩)
      rw [hx hn,smul_zero]
    · have hn : R<‖x‖ := by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hR
      rw [h0 n x hn];simp
  obtain ⟨hv',hg'⟩ := KWExh371.cutoff_convergence χ (fun n => (hχ n).continuous) h01 h1
    (fun n j x => fderiv ℝ (χ n) x (Pi.single j 1))
    (fun n j => ((hχ n).continuous_fderiv (by simp)).clm_apply continuous_const)
    C (fun n j x => hC n x j) (u:E) ((core d h).adjoint u) (fun n => (v n:E))
    (fun n => (core d h).adjoint (v n)) hv hg
  exact (core d h).graph.isClosed_topologicalClosure.mem_of_tendsto (hv'.prodMk_nhds hg') (.of_forall hgph)

theorem zero_of_minimum_graph (d : Data) (h : ScalarSmooth d) (u : (core d h).adjoint.domain)
    (he : (core d h).adjoint u=Complex.I • (u:E))
    (hg : ((u:E),(core d h).adjoint u)∈(core d h).graph.topologicalClosure) : (u:E)=0 := by
  have p := closed_graph d h
  rw [p.1.graph_closure_eq_closure_graph] at hg
  obtain ⟨w,hw,hA⟩ := (LinearPMap.mem_graph_iff _).mp hg
  have hn := Deficiency1417.shift_norm_sq (core d h).closure p.2.2.2.2 Complex.I (by simp) w
  have eq : (core d h).closure w=Complex.I • (w:E) := by rw [hw,hA,he]
  change ‖(core d h).closure w-Complex.I • (w:E)‖^2=_ at hn
  rw [eq,sub_self,norm_zero,zero_pow (by decide),Complex.norm_I,one_pow,one_mul] at hn
  have hz : ‖(w:E)‖=0 := by nlinarith [sq_nonneg ‖Complex.I • (w:E)‖]
  exact hw.symm.trans (norm_eq_zero.mp hz)

theorem positive_defect_reaches_floor (d : Data) (h : ScalarSmooth d) (u : (core d h).adjoint.domain)
    (he : (core d h).adjoint u=Complex.I • (u:E)) (hn : (u:E)≠0) (a : ℝ) (ha : 0<a) :
    ¬∀ᵐ x ∂muX, x 2<a → ((u:E):X3→CValue) x=0 :=
  fun e => hn (zero_of_minimum_graph d h u he (away_floor_graph d h u ha e))

end Input2ActualDomain
