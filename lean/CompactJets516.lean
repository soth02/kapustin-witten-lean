import Compact516
set_option autoImplicit false
noncomputable section
namespace KWExtract516
open Filter Set KWCoordinateLaplacian KWMinimumTarget KWLimit513
open scoped Topology ContDiff

@[reducible]
noncomputable def Jet (j : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin j => Point) ℝ

noncomputable def jetTriple (v : Point → ℝ) (p : Point) : Jet 0 × Jet 1 × Jet 2 :=
  (iteratedFDeriv ℝ 0 v p, iteratedFDeriv ℝ 1 v p, iteratedFDeriv ℝ 2 v p)

theorem compact_three_jets (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ scalarHalfSpace) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ g : K → Jet 0 × Jet 1 × Jet 2,
      Continuous g ∧ TendstoUniformly (fun k (p : K) => jetTriple (v (phi k)) p) g atTop := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : FiniteDimensional ℝ (Jet 0) := jet_finiteDimensional 0
  letI : FiniteDimensional ℝ (Jet 1) := jet_finiteDimensional 1
  letI : FiniteDimensional ℝ (Jet 2) := jet_finiteDimensional 2
  obtain ⟨N, hreg, hbound, heq⟩ := hb K hK hKH
  obtain ⟨C0, hC0⟩ := hbound 0 (by omega)
  obtain ⟨C1, hC1⟩ := hbound 1 (by omega)
  obtain ⟨C2, hC2⟩ := hbound 2 (by omega)
  obtain ⟨phi, hphi, g, hg, hlim⟩ := compact_subsequence
    (fun n (p : K) => jetTriple (v (n + N)) p) (max C0 (max C1 C2))
    (by
      intro n p
      simp only [jetTriple, Prod.norm_def, max_le_iff]
      exact ⟨(hC0 _ (by omega) _ p.property).trans (le_max_left _ _),
        (hC1 _ (by omega) _ p.property).trans ((le_max_left _ _).trans (le_max_right _ _)),
        (hC2 _ (by omega) _ p.property).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
    (by
      intro eps heps
      obtain ⟨d0, hd0, h0⟩ := heq 0 (by omega) eps heps
      obtain ⟨d1, hd1, h1⟩ := heq 1 (by omega) eps heps
      obtain ⟨d2, hd2, h2⟩ := heq 2 (by omega) eps heps
      refine ⟨min d0 (min d1 d2), lt_min hd0 (lt_min hd1 hd2), ?_⟩
      intro n p q hpq
      have hdist : dist (p : Point) (q : Point) < min d0 (min d1 d2) := hpq
      simp only [jetTriple, Prod.dist_eq, max_lt_iff]
      exact ⟨h0 _ (by omega) _ p.property _ q.property (hdist.trans_le (min_le_left _ _)),
        h1 _ (by omega) _ p.property _ q.property (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
        h2 _ (by omega) _ p.property _ q.property (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩)
  exact ⟨fun k => phi k + N, fun a b hab => Nat.add_lt_add_right (hphi hab) N, g, hg, hlim⟩

theorem compact_value_control (K : Set Point) (hK : IsCompact K)
    (hKH : K ⊆ scalarHalfSpace) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ g : K → Jet 0 × Jet 1 × Jet 2,
      Continuous g ∧ TendstoUniformly
        (fun k (p : K) => jetTriple ((fun (_ : ℕ) (_ : Point) => (1 : ℝ)) (phi k)) p) g atTop :=
  compact_three_jets _ (constant_bounds 1) K hK hKH

end KWExtract516
