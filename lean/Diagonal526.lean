import Reindex526
import Mathlib.Topology.Compactness.SigmaCompact
set_option autoImplicit false
noncomputable section
namespace KWExtract526
open Filter Set KWCoordinateLaplacian KWMinimumTarget KWLimit513
open scoped Topology ContDiff

noncomputable def exhaustion : CompactExhaustion scalarHalfSpace := by
  letI := KWExtract520.halfSpace_open.locallyCompactSpace
  exact CompactExhaustion.choice scalarHalfSpace
noncomputable def compactSet (m : ℕ) : Set Point := Subtype.val '' (exhaustion m)
theorem compactSet_compact (m : ℕ) : IsCompact (compactSet m) :=
  (exhaustion.isCompact m).image continuous_subtype_val
theorem compactSet_subset (m : ℕ) : compactSet m ⊆ scalarHalfSpace := by
  rintro x ⟨y, _, rfl⟩
  exact y.property
theorem compactSet_cofinal (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ scalarHalfSpace) :
    ∃ m, K ⊆ compactSet m := by
  have hc : IsCompact ((Subtype.val : scalarHalfSpace → Point) ⁻¹' K) :=
    (Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff (by simpa using hKH)).mpr hK
  obtain ⟨m, hm⟩ := exhaustion.exists_superset_of_isCompact hc
  refine ⟨m, ?_⟩
  intro x hx
  exact ⟨⟨x, hKH hx⟩, hm hx, rfl⟩

noncomputable def refineMap (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (m : ℕ) (p : {phi : ℕ → ℕ // StrictMono phi}) : ℕ → ℕ :=
  Classical.choose (KWExtract520.compact_jet_cauchy (v ∘ p.val)
    (localC2Bounds_comp v hb p.val p.property) (compactSet m)
    (compactSet_compact m) (compactSet_subset m))
theorem refineMap_spec (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (m : ℕ) (p : {phi : ℕ → ℕ // StrictMono phi}) :
    StrictMono (refineMap v hb m p) ∧ UniformCauchySeqOn
      (fun k => KWExtract516.jetTriple (v (p.val (refineMap v hb m p k)))) atTop (compactSet m) :=
  Classical.choose_spec (KWExtract520.compact_jet_cauchy (v ∘ p.val)
    (localC2Bounds_comp v hb p.val p.property) (compactSet m)
    (compactSet_compact m) (compactSet_subset m))
noncomputable def chain (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v) :
    ℕ → {phi : ℕ → ℕ // StrictMono phi}
  | 0 => ⟨id, strictMono_id⟩
  | m+1 => ⟨(chain v hb m).val ∘ refineMap v hb m (chain v hb m),
    (chain v hb m).property.comp (refineMap_spec v hb m (chain v hb m)).1⟩
theorem chain_succ (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v) (m k : ℕ) :
    (chain v hb (m+1)).val k = (chain v hb m).val (refineMap v hb m (chain v hb m) k) := rfl

theorem chain_tail (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v) (m n : ℕ) (hmn : m ≤ n) :
    ∀ k, ∃ l, k ≤ l ∧ (chain v hb n).val k = (chain v hb m).val l := by
  induction n, hmn using Nat.le_induction with
  | base => exact fun k => ⟨k, le_rfl, rfl⟩
  | succ n hn ih =>
    intro k
    obtain ⟨l, hl, he⟩ := ih (refineMap v hb n (chain v hb n) k)
    exact ⟨l, ((refineMap_spec v hb n (chain v hb n)).1.id_le k).trans hl,
      (chain_succ v hb n k).trans he⟩
noncomputable def diagonal (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v) (n : ℕ) : ℕ :=
  (chain v hb (n+1)).val n

theorem diagonal_strictMono (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v) :
    StrictMono (diagonal v hb) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hle : (chain v hb (n+1)).val n ≤ (chain v hb (n+2)).val n := by
    rw [chain_succ]
    exact (chain v hb (n+1)).property.monotone ((refineMap_spec v hb (n+1) (chain v hb (n+1))).1.id_le n)
  exact hle.trans_lt ((chain v hb (n+2)).property (Nat.lt_succ_self n))

theorem chain_cauchy (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v) (m : ℕ) :
    UniformCauchySeqOn (fun k => KWExtract516.jetTriple (v ((chain v hb (m+1)).val k))) atTop (compactSet m) :=
  (refineMap_spec v hb m (chain v hb m)).2
end KWExtract526
