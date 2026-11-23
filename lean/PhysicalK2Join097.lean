/-
Packet 097 -- the parent join.

Reduces the P097 target

  `physicalK2_nonneg097 : 0 ≤ KWPhysK2096.physForm096 h z`

to exactly three named finite obligations about the FROZEN table `Ktab097`:

  * `hK`      -- the physical matrix equals the emitted table (lanes A and B);
  * `hcross`  -- cross-block entries of the column-restricted TABLE vanish (lane C);
  * `hblocks` -- the fourteen accepted block signs, read on the TABLE (lane C
                 restrictions + the accepted 094/095 consumers).

None of these is a positivity assumption about the physical matrix: `hblocks` is
the accepted 094/095 sign statement transported along `hK`, and `hK`/`hcross` are
pure finite identities.  The coordinate transport, its surjectivity and the
partition are already discharged inside the accepted `physicalK2_nonneg096_of_blockSets`.

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import SparseData097
import PhysicalJoin096
import BlockSigns096

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWJoin097

open Finset KWPhysK2096 KWCoords096 KWMatrix062

/-- The column-restricted entry of the emitted table is the column-restricted
entry of the physical matrix, once the two agree entrywise. -/
theorem Kc_congr097 (h : ℝ)
    (hK : ∀ a b : Fin 48, Kphys2_096 h a b = KWSparse097.Ktab097 h a b)
    (a b : Fin 48) :
    Kc096 (Kphys2_096 h) a b = Kc096 (KWSparse097.Ktab097 h) a b := by
  have : (fun i j => Kphys2_096 h i j) = (fun i j => KWSparse097.Ktab097 h i j) := by
    funext i j; exact hK i j
  simpa only [this] using rfl

/-- **P097, reduced to the three table obligations.**  Interior height, every real
48-vector, unchanged actual `physForm096`. -/
theorem physicalK2_nonneg097_of_table (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hK : ∀ a b : Fin 48, Kphys2_096 h a b = KWSparse097.Ktab097 h a b)
    (hcross : ∀ a b : Fin 48, blockOf062 a ≠ blockOf062 b →
      Kc096 (KWSparse097.Ktab097 h) a b = 0)
    (hblocks : ∀ (y : Fin 48 → ℝ) (p : Fin 14),
      0 ≤ ∑ a ∈ blockSet062 p, ∑ b ∈ blockSet062 p,
            y a * Kc096 (KWSparse097.Ktab097 h) a b * y b)
    (z : Fin 48 → ℝ) :
    0 ≤ physForm096 h z := by
  refine physicalK2_nonneg096_of_blockSets h h0 h1 (fun a b hab => ?_) (fun y p => ?_) z
  · rw [Kc_congr097 h hK a b]; exact hcross a b hab
  · have := hblocks y p
    calc (0 : ℝ) ≤ ∑ a ∈ blockSet062 p, ∑ b ∈ blockSet062 p,
              y a * Kc096 (KWSparse097.Ktab097 h) a b * y b := this
      _ = ∑ a ∈ blockSet062 p, ∑ b ∈ blockSet062 p,
              y a * Kc096 (Kphys2_096 h) a b * y b := by
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
            rw [Kc_congr097 h hK a b]

/-- The same reduction with the physical/table bridge phrased through the two
block tables that lanes A and B actually produce. -/
theorem table_bridge097 (h : ℝ)
    (hR : ∀ i j : Fin 24, R096 h i j = KWSparse097.Rtab097 h i j)
    (hS : ∀ i j : Fin 24, S096 h i j = KWSparse097.Stab097 h i j)
    (hasm : ∀ a b : Fin 48,
      KWSparse097.Ktab097 h a b =
        (if a.val < 24 then
           (if b.val < 24 then
              KWSparse097.Rtab097 h (half096 a) (half096 b)
                + (if half096 a = half096 b then 4 / p096 h + 2 else 0)
            else -2 * KWSparse097.Stab097 h (half096 a) (half096 b))
         else
           (if b.val < 24 then 2 * KWSparse097.Stab097 h (half096 a) (half096 b)
            else KWSparse097.Rtab097 h (half096 a) (half096 b)
                   + (if half096 a = half096 b then 4 / p096 h + 2 else 0))))
    (a b : Fin 48) :
    Kphys2_096 h a b = KWSparse097.Ktab097 h a b := by
  rw [hasm a b]
  simp only [Kphys2_096, Rd096, hR, hS]

end KWJoin097
