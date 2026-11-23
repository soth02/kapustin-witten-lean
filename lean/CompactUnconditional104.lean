/-
Packet 104 (frozen B4-C plan) -- the UNCONDITIONAL summed compact density identity.

The accepted branch `actual-compact-join-010` proved the compact FTC statement
CONDITIONALLY on three integrabilities it did not supply:

    IntervalIntegrable f010 / D010 / Vraw010  on  a..b.

This module discharges all three from accepted suppliers only, and therefore
states the B4 compact clause with NO integrability and NO coefficient premise:

  * `f010 = profileDensity090` is integrable on the whole open height interval
    by accepted `KWProfileFinal090.profile_integrable090` (packet 090, clause 1);
  * `D010` IS the frozen 103 derivative energy `KWReduced103.derivative103`
    (definitional), integrable on `I101` by accepted
    `KWPiconeCoord103.picone_coordinates103`;
  * `Vraw010` IS the frozen 103 RAW potential `KWReduced103.rawPotential103`
    (three literal `Finset` splittings), integrable on `I101` by accepted
    `KWRawPotential103.raw_potential_integral103`.

`0 < a`, `a < b`, `b < 1` put `Ι a b` inside `Set.Ioo 0 1 = I101`, so each
`IntegrableOn` restricts to the compact window.  Nothing else is added: the
hypothesis block is exactly the ORIGINAL domain block of the accepted 010
statements.
-/
import CompactJoin010
import PiconeCoordinates103
import RawPotential103
import ProfileFinal090

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory

noncomputable section

namespace KWCompact104

open Finset
open KWInteger084 KWData086 KWCompact010 KWCurrent009

/-! ### The two literal alias identifications -/

/-- `D010` IS the frozen 103 derivative energy: same `p096` weight, same two
`Fin 24` square sums, same order.  Definitional. -/
theorem D010_eq104 (q : Pair084) (r : ℝ) :
    (fun h : ℝ => D010 q r h) = KWReduced103.derivative103 q r := rfl

/-- `sSum101` IS the frozen `v * S * u` pairing of 010.  Definitional. -/
theorem sSum_eq104 (q : Pair084) (r h : ℝ) :
    KWPotentialIntegral101.sSum101 q r h
      = Qf009 (vMer086 q r h) (KWPhysK2096.S096 h) (uMer086 q r h) := rfl

/-- `rSum101` IS `Ru010 + Rv010`: one `Finset` sum splitting in each index. -/
theorem rSum_eq104 (q : Pair084) (r h : ℝ) :
    KWPotentialIntegral101.rSum101 q r h = Ru010 q r h + Rv010 q r h := by
  simp only [KWPotentialIntegral101.rSum101, Ru010, Rv010, Qf009,
    Finset.sum_add_distrib]

/-- `mass101` IS the unweighted square sum of `M010`: one `Finset` splitting. -/
theorem mass_eq104 (q : Pair084) (r h : ℝ) :
    KWPotentialIntegral101.mass101 q r h
      = (∑ i : Fin 24, (uMer086 q r h) i ^ 2) + ∑ i : Fin 24, (vMer086 q r h) i ^ 2 := by
  simp only [KWPotentialIntegral101.mass101, KWPotential100.mass100,
    Finset.sum_add_distrib]

/-- **`Vraw010` IS the frozen 103 RAW potential.**  No hypotheses: the `+2*mass`
shift of `potential101` is absent on BOTH sides. -/
theorem Vraw010_eq104 (n : ℤ) (q : Pair084) (r h : ℝ) :
    Vraw010 n q r h = KWReduced103.rawPotential103 n q r h := by
  unfold Vraw010 M010 Sterm010 KWReduced103.rawPotential103
  -- the three rewrites close the goal by `rfl`; no `ring` step is needed.
  rw [rSum_eq104 q r h, mass_eq104 q r h, sSum_eq104 q r h]

/-! ### The three compact integrabilities, from accepted suppliers only -/

/-- `Ι a b ⊆ Set.Ioo 0 1` under the ORIGINAL domain hypotheses. -/
theorem uIoc_subset104 {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Set.uIoc a b ⊆ Set.Ioo (0 : ℝ) 1 := by
  rw [Set.uIoc_of_le hab.le]
  intro x hx
  exact ⟨ha.trans hx.1, lt_of_le_of_lt hx.2 hb⟩

/-- **Clause 2 of the B4 obligation card, UNCONDITIONAL.**  The three compact
integrabilities that the accepted 010 branch assumed. -/
theorem compact_integrabilities104 (n : ℤ) (q : Pair084) (r a b : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hmode : Mode084 n q r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IntervalIntegrable (fun h => f010 n q r h) volume a b
      ∧ IntervalIntegrable (fun h => D010 q r h) volume a b
      ∧ IntervalIntegrable (fun h => Vraw010 n q r h) volume a b := by
  have hsub := uIoc_subset104 ha hab hb
  have hf : IntegrableOn (fun h => f010 n q r h) (Set.Ioo (0 : ℝ) 1) volume :=
    KWProfileFinal090.profile_integrable090 q hq n r hr hmode
  have hD : IntegrableOn (fun h => D010 q r h) (Set.Ioo (0 : ℝ) 1) volume :=
    (KWPiconeCoord103.picone_coordinates103 n q hq r hr hn hmode).1
  have hV : IntegrableOn (fun h => Vraw010 n q r h) (Set.Ioo (0 : ℝ) 1) volume := by
    have h0 := (KWRawPotential103.raw_potential_integral103 n q hq r hr hn hmode).1
    have hfun : (fun h : ℝ => Vraw010 n q r h) = KWReduced103.rawPotential103 n q r :=
      funext fun h => Vraw010_eq104 n q r h
    rw [hfun]
    exact h0
  exact ⟨intervalIntegrable_iff.2 (hf.mono_set hsub),
    intervalIntegrable_iff.2 (hD.mono_set hsub),
    intervalIntegrable_iff.2 (hV.mono_set hsub)⟩

/-! ### The primary event -/

/-- **B4 clause 2 + clause 3, UNCONDITIONAL.**  For an ORIGINAL admissible core
pair at integer mode `n ≥ 2` and any compact interior window `0 < a < b < 1`:
all four clause-2 integrands are interval integrable, and the summed actual
compact density identity holds with the exact boundary orientation `J b - J a`
and the RAW potential (no `+2*mass`).  No integrability premise and no
coefficient premise survives. -/
theorem actual_compact_density104 (n : ℤ) (q : Pair084) (r a b : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hmode : Mode084 n q r)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    IntervalIntegrable (fun h => f010 n q r h) volume a b
      ∧ IntervalIntegrable (fun h => D010 q r h) volume a b
      ∧ IntervalIntegrable (fun h => Vraw010 n q r h) volume a b
      ∧ IntervalIntegrable (fun h => deriv (fun t : ℝ => J010 n q r t) h) volume a b
      ∧ (∫ h in a..b, f010 n q r h)
          = (∫ h in a..b, D010 q r h) + (∫ h in a..b, Vraw010 n q r h)
            + current009 n q r b - current009 n q r a := by
  obtain ⟨hf, hD, hV⟩ := compact_integrabilities104 n q r a b hq hr hn hmode ha hab hb
  exact ⟨hf, hD, hV,
    derivJ_integrable010 n q r a b hq hr hn hmode ha hab hb hf hD hV,
    actual_compact_density010_of n q r a b hq hr hn hmode ha hab hb hf hD hV⟩

end KWCompact104

end

#check @KWCompact104.D010_eq104
#check @KWCompact104.Vraw010_eq104
#check @KWCompact104.compact_integrabilities104
#check @KWCompact104.actual_compact_density104
#print axioms KWCompact104.compact_integrabilities104
#print axioms KWCompact104.actual_compact_density104
