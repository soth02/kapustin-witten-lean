import Hmu396
/-! Job 401, route (A) chart step: for every `hmuNorm`-Cauchy sequence of `H_mu` classes, the weighted
field `hF` and the four scaled derivatives `hD i` converge uniformly on the open chart cube `Q0box`.
This is the "chart limit" stage of route (A) only: it does NOT show that the limits come from an element
of `HmuS` (derivative identification, Hoelder bounds of the limit, seam matching of `lift` on `Slab`),
so it does NOT discharge `HmuQBanach`. -/
noncomputable section
open scoped Classical Topology
open Filter Set
set_option linter.unusedSectionVars false

namespace KWHmu401
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370 KWFmu387 KWHmu396

/-- Class-level weighted field (`hF` of any representative). -/
def PhiF (k : ℕ) (mu : ℝ) (x : HmuQ k mu) : Point → St := fun p => (rS (p 3)) ^ (-mu) • Tq k mu x p

/-- Class-level scaled derivative (`hD i` of any representative). -/
def PhiD (k : ℕ) (mu : ℝ) (i : Fin 4) (x : HmuQ k mu) : Point → St :=
  fun p => rS (p 3) • fderiv ℝ (PhiF k mu x) p (Pi.single i 1)

theorem PhiF_mk {k : ℕ} {mu : ℝ} (v : HmuSub k mu) : PhiF k mu (mkH k mu v) = hF k mu (v : MState k) := rfl

theorem PhiD_mk {k : ℕ} {mu : ℝ} (i : Fin 4) (v : HmuSub k mu) :
    PhiD k mu i (mkH k mu v) = hD k mu (v : MState k) i := rfl

theorem c0Norm_le_hmuNorm_F (k : ℕ) (mu : ℝ) (v : MState k) :
    c0Norm k (1/3) (hF k mu v) ≤ hmuNorm k (1/3) mu v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => c0Norm_nonneg k (1/3) _)

theorem c0Norm_le_hmuNorm_D (k : ℕ) (mu : ℝ) (v : MState k) (i : Fin 4) :
    c0Norm k (1/3) (hD k mu v i) ≤ hmuNorm k (1/3) mu v :=
  le_add_of_nonneg_of_le (c0Norm_nonneg k (1/3) _)
    (Finset.single_le_sum (f := fun j => c0Norm k (1/3) (hD k mu v j))
      (fun j _ => c0Norm_nonneg k (1/3) _) (Finset.mem_univ i))

theorem pt_le_c0Norm {k : ℕ} {C : ℝ} {F : Point → St} (h : C0Bound k (1/3) C F) {p : Point}
    (hp : p ∈ Q0box k) : ‖F p‖ ≤ c0Norm k (1/3) F :=
  le_trans (le_ciSup (supQ_bdd h) (⟨p, hp⟩ : Q0box k)) (le_add_of_nonneg_right (holQ_nonneg k (1/3) F))

/-- Pointwise bound of the class-level field by the quotient norm, on `Q0box`. -/
theorem PhiF_le {k : ℕ} {mu : ℝ} (x : HmuQ k mu) {p : Point} (hp : p ∈ Q0box k) : ‖PhiF k mu x p‖ ≤ ‖x‖ := by
  obtain ⟨v, rfl⟩ := mkH_surj x
  obtain ⟨C, -, h0, -⟩ := hmu_bounds k mu (v : MState k) v.2
  rw [PhiF_mk, norm_mkH]
  exact (pt_le_c0Norm h0 hp).trans (c0Norm_le_hmuNorm_F k mu _)

/-- Pointwise bound of the class-level scaled derivatives by the quotient norm, on `Q0box`. -/
theorem PhiD_le {k : ℕ} {mu : ℝ} (i : Fin 4) (x : HmuQ k mu) {p : Point} (hp : p ∈ Q0box k) :
    ‖PhiD k mu i x p‖ ≤ ‖x‖ := by
  obtain ⟨v, rfl⟩ := mkH_surj x
  obtain ⟨C, -, -, hi⟩ := hmu_bounds k mu (v : MState k) v.2
  rw [PhiD_mk, norm_mkH]
  exact (pt_le_c0Norm (hi i) hp).trans (c0Norm_le_hmuNorm_D k mu _ i)

theorem PhiF_sub {k : ℕ} {mu : ℝ} (x y : HmuQ k mu) (p : Point) :
    PhiF k mu x p - PhiF k mu y p = PhiF k mu (x - y) p := by
  simp only [PhiF, map_sub, Pi.sub_apply, smul_sub]

theorem PhiD_sub {k : ℕ} {mu : ℝ} (i : Fin 4) (x y : HmuQ k mu) {p : Point} (hp : p ∈ Q0box k) :
    PhiD k mu i x p - PhiD k mu i y p = PhiD k mu i (x - y) p := by
  obtain ⟨v, rfl⟩ := mkH_surj x
  obtain ⟨w, rfl⟩ := mkH_surj y
  have e : mkH k mu v - mkH k mu w = mkH k mu (v + (-1 : ℝ) • w) := by
    rw [map_add, map_smul, neg_one_smul, sub_eq_add_neg]
  have ha := hD_add k mu (v : MState k) (((-1 : ℝ) • w : HmuSub k mu) : MState k) v.2 ((-1 : ℝ) • w).2 i p hp
  have hs := hD_smul k mu (-1) (w : MState k) w.2 i p hp
  rw [e, PhiD_mk, PhiD_mk, PhiD_mk, Submodule.coe_add, ha, Pi.add_apply, Submodule.coe_smul, hs,
    Pi.smul_apply, neg_one_smul, sub_eq_add_neg]

/-- Generic step: a class-level family that is additive on `Q0box` and bounded by the norm converts every
Cauchy sequence into a uniformly convergent one on `Q0box` (target `St` complete by instance). -/
theorem chart_limit {k : ℕ} {mu : ℝ} (Phi : HmuQ k mu → Point → St)
    (hsub : ∀ x y, ∀ p ∈ Q0box k, Phi x p - Phi y p = Phi (x - y) p)
    (hb : ∀ x, ∀ p ∈ Q0box k, ‖Phi x p‖ ≤ ‖x‖) (u : ℕ → HmuQ k mu) (hu : CauchySeq u) :
    ∃ G : Point → St, TendstoUniformlyOn (fun n => Phi (u n)) G atTop (Q0box k) := by
  have hU : UniformCauchySeqOn (fun n => Phi (u n)) atTop (Q0box k) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn p hp => ?_⟩
    rw [dist_eq_norm, hsub _ _ p hp]
    exact lt_of_le_of_lt (hb _ p hp) (by rw [← dist_eq_norm]; exact hN m hm n hn)
  have h1 : ∀ p ∈ Q0box k, ∃ g, Tendsto (fun n => Phi (u n) p) atTop (𝓝 g) :=
    fun p hp => cauchySeq_tendsto_of_complete (hU.cauchySeq hp)
  choose! G hG using h1
  exact ⟨G, hU.tendstoUniformlyOn_of_tendsto hG⟩

/-- (R-A chart stage) every Cauchy sequence of `H_mu` classes has uniform chart limits on `Q0box` of its
weighted field and of each of its four scaled derivatives. -/
theorem chart_limits {k : ℕ} {mu : ℝ} (u : ℕ → HmuQ k mu) (hu : CauchySeq u) :
    (∃ F : Point → St, TendstoUniformlyOn (fun n => PhiF k mu (u n)) F atTop (Q0box k)) ∧
    ∀ i : Fin 4, ∃ G : Point → St, TendstoUniformlyOn (fun n => PhiD k mu i (u n)) G atTop (Q0box k) :=
  ⟨chart_limit (PhiF k mu) (fun x y p _ => PhiF_sub x y p) (fun x p hp => PhiF_le x hp) u hu,
   fun i => chart_limit (PhiD k mu i) (fun x y p hp => PhiD_sub i x y hp) (fun x p hp => PhiD_le i x hp) u hu⟩

end KWHmu401
