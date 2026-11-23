import KerRealLocalEncodedExtension857
import KerRealA7RemovableOfLocal827
import SpatialHelpers860
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology
namespace KerRealLocalSpatialExtension860
theorem bounded_inhomogeneous_CR_removable :
    ∀ (U : Set KWA3StaticSlices.SpatialPoint), IsOpen U →
      ∀ (r : ℝ) (p : KWA3StaticSlices.SpatialPoint),
        p ∈ U → p 0 = r → p 1 = 0 →
      ∀ (weight : KWA3StaticSlices.SpatialPoint → ℝ)
        (f c K : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue),
        ContDiffOn ℝ (∞ : WithTop ℕ∞) weight U →
        (∀ z ∈ U, 0 < weight z) →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) c U →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) K U →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) f
          {z | z ∈ U ∧ ¬ (z 0 = r ∧ z 1 = 0)} →
        (∃ C : ℝ, ∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) → ‖f z‖ ≤ C) →
        (∀ z ∈ U, ¬ (z 0 = r ∧ z 1 = 0) →
          KWSequential713.MuRelations weight c K f z) →
        ∃ (V : Set KWA3StaticSlices.SpatialPoint)
          (m : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue),
          IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
          ContDiffOn ℝ (∞ : WithTop ℕ∞) m V ∧
          (∀ z ∈ V, ¬ (z 0 = r ∧ z 1 = 0) → m z = f z) ∧
          ∀ z ∈ V, KWSequential713.MuRelations weight c K m z := by
  intro U hU r p hp hp0 hp1 weight f c K hw hpos hc hK hf hbound hrel
  obtain ⟨R, hR, J, hJ, hpJ, hcyl, G, hG, hGa, _hGd⟩ :=
    KerRealLocalEncodedExtension857.encoded_local_extension
      U hU r p hp hp0 hp1 weight f c K hw hpos hc hK hf hbound hrel
  let C : Set (ℂ × ℝ) := {u | ‖u.1‖ < R ∧ u.2 ∈ J}
  let V : Set KWA3StaticSlices.SpatialPoint := (phi r) ⁻¹' C
  let m : KWA3StaticSlices.SpatialPoint → KWSequential713.PairValue :=
    fun z => KerRealRemovableCRBridge829.decode (G (phi r z))
  have hCo : IsOpen C := (isOpen_lt continuous_fst.norm continuous_const).inter
    (hJ.preimage continuous_snd)
  have hVo : IsOpen V := hCo.preimage (phi_smooth r).continuous
  have hpV : p ∈ V := by
    change ‖(phi r p).1‖ < R ∧ p 2 ∈ J
    simpa [phi, hp0, hp1] using And.intro hR hpJ
  have hVU : V ⊆ U := by
    intro z hz
    have hz' : ‖(phi r z).1‖ < R ∧ (phi r z).2 ∈ J := hz
    have he := hcyl (phi r z).1 (phi r z).2 (by linarith [hz'.1]) hz'.2
    simpa only [embed_phi] using he
  have hm : ContDiffOn ℝ (∞ : WithTop ℕ∞) m V :=
    decode_smooth.comp_contDiffOn (hG.comp (phi_smooth r).contDiffOn (fun _ hz => hz))
  have hagree : ∀ z ∈ V, ¬ (z 0 = r ∧ z 1 = 0) → m z = f z := by
    intro z hz hn
    have hz' : ‖(phi r z).1‖ < R ∧ (phi r z).2 ∈ J := hz
    have hn' : (phi r z).1 ≠ 0 := by
      apply (KerRealLocalEncodedExtension857.embed_off_line_iff r (phi r z).1 (phi r z).2).mp
      simpa only [embed_phi] using hn
    change KerRealRemovableCRBridge829.decode (G (phi r z)) = f z
    rw [hGa _ _ hz'.1 hn' hz'.2, embed_phi,
      KerRealRemovableCRBridge829.decode_encode]
  refine ⟨V, m, hVo, hpV, hVU, hm, hagree, ?_⟩
  apply relations_extend_line r V hVo weight c K m
    (hw.continuousOn.mono hVU) (fun z hz => ne_of_gt (hpos z (hVU hz)))
    (hc.mono hVU) (hK.mono hVU) hm
  intro z hz hn
  have hopen : IsOpen {z : KWA3StaticSlices.SpatialPoint |
      z ∈ V ∧ ¬ (z 0 = r ∧ z 1 = 0)} :=
    hVo.inter (((isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply 1) continuous_const)).isOpen_compl)
  have heq : m =ᶠ[𝓝 z] f := by
    filter_upwards [hopen.mem_nhds ⟨hz, hn⟩] with q hq
    exact hagree q hq.1 hq.2
  exact (KerRealStep5RowA7RemovableFillIn789.muRelations_congr_nhds
    weight c K m f z heq).mpr (hrel z (hVU hz) hn)
end KerRealLocalSpatialExtension860
