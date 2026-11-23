import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod

set_option autoImplicit false
open MeasureTheory Set
namespace Input2ProfileNullShift497

theorem shift_preserving (c : ℝ) : MeasurePreserving
    (fun p : ℝ × ℝ => (p.1,p.2+c)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_add_right (volume : Measure ℝ) c)

theorem periodic_null (P : ℝ × ℝ → Prop) (L : ℝ) (hL : 0 < L)
    (hp : ∀ (b x : ℝ) (n : ℤ), P (b, x + n * L) ↔ P (b,x))
    (hbase : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) L → P p) (t : ℝ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ∈ Ioo (0:ℝ) 1 → P (p.1,p.2+t) := by
  have he : (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) L : Set (ℝ × ℝ)) =ᵐ[volume]
      (Ioo (0:ℝ) 1 ×ˢ Ico (0:ℝ) L) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq (Filter.Eventually.of_forall fun _ => rfl) Ioo_ae_eq_Ico
  have hb : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      p ∈ Ioo (0:ℝ) 1 ×ˢ Ico (0:ℝ) L → P p := by
    filter_upwards [hbase, he] with p h hmem
    exact fun hq => h (hmem.mpr hq)
  have hn : ∀ n : ℤ, ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      p.1 ∈ Ioo (0:ℝ) 1 → p.2 + n * L ∈ Ico (0:ℝ) L → P p := by
    intro n
    have ha := (shift_preserving ((n:ℝ)*L)).quasiMeasurePreserving.ae hb
    filter_upwards [ha] with p h hfirst hsecond
    exact (hp p.1 p.2 n).mp (h ⟨by simpa using hfirst, by simpa using hsecond⟩)
  have hall : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.1 ∈ Ioo (0:ℝ) 1 → P p := by
    filter_upwards [ae_all_iff.mpr hn] with p h hfirst
    obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ico hL p.2 0
    exact h n hfirst (by simpa only [zero_add, zsmul_eq_mul] using hn)
  have ha := (shift_preserving t).quasiMeasurePreserving.ae hall
  simpa using ha
end Input2ProfileNullShift497
