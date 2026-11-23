import Cover328
/-! Job 328: instantiate the accepted named obligation `PieceCoverP` with lattice translates of the accepted chart box
and discharge card (i) through the accepted conditional consumer `KWG2318.HmuS_sub_HmuS2_of_piecesP`. -/
noncomputable section
open Set Filter Metric
open scoped Topology Classical

namespace KWG2328
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHoelder283S KWG1305S KWG2318

/-- Every `HmuS` element satisfies the 318 named obligation, with pieces = sixteen lattice translates of
`Box k (x₀ 3 / 2) ((x₀ 3 + 4) / 2)`. -/
theorem pieceCoverP_of_HmuS {k : ℕ} {mu : ℝ} {v : MState k} (hv : v ∈ HmuS k mu) : PieceCoverP k mu v := by
  intro x₀ hx
  obtain ⟨hx0, hx4⟩ := hx
  have h0 : 0 < x₀ 3 / 2 := by linarith
  have hab : x₀ 3 / 2 < (x₀ 3 + 4) / 2 := by linarith
  have h4 : (x₀ 3 + 4) / 2 < 4 := by linarith
  have hα : x₀ 3 / 2 < x₀ 3 := by linarith
  have hβ : x₀ 3 < (x₀ 3 + 4) / 2 := by linarith
  obtain ⟨τ, hτ, hcov⟩ := lattice_cover k hab hα hβ
  let e := Fintype.equivFin (Fin 4 → Bool)
  refine ⟨Fintype.card (Fin 4 → Bool), fun j => TBox k (x₀ 3 / 2) ((x₀ 3 + 4) / 2) (τ + sigma k (e.symm j)),
    fun j => TBox_open _ _ _ _, fun j => TBox_convex _ _ _ _,
    fun j => closure_TBox_slab hab h0 h4 (hτ.add (sigma_lattice k _)).1, ?_,
    fun j i => partial_modulus_tbox hv h0 hab h4 (hτ.add (sigma_lattice k _)) i⟩
  convert hcov using 1
  ext p
  simp only [mem_iUnion]
  exact ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨e s, by simpa using h⟩⟩

/-- Card (i): `HmuS k mu ⊆ HmuS2 k mu` for every `k`, `mu`, through the accepted conditional consumer. -/
theorem HmuS_sub_HmuS2 (k : ℕ) (mu : ℝ) : HmuS k mu ⊆ HmuS2 k mu :=
  HmuS_sub_HmuS2_of_piecesP fun _ hv => pieceCoverP_of_HmuS hv

/-- `G2Prop k mu` for every `k`, `mu` (accepted 318 `G2_of_pieces` on the same pieces). -/
theorem G2 (k : ℕ) (mu : ℝ) : G2Prop k mu :=
  G2_of_pieces fun _ hv => PieceCover_of_P (pieceCoverP_of_HmuS hv)

end KWG2328
