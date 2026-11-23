/-
Packet 100 lane C -- the potential/physical-form expansion.

Everything below is an identity between the FROZEN objects
`KWPotential100.mass100 / pack100 / potential100` (module `PotentialData100`)
and the FROZEN accepted family `KWUniform099.physFormN099` (module
`UniformData099`).  No new matrix, no new coordinates: `pack100` is the
identity read of the two real 24-vectors into the ACTUAL `Fin 48`
coordinates, and both cross blocks are preserved.

  (C1) mass_eq100 : the packed Euclidean square IS `mass100`   (UNCONDITIONAL)
  (C2) form_eq100 : `potential100 = physFormN099 ∘ pack100`
       conditional ONLY on the explicit skewness hypothesis `hskew`.

The `Fin 48 = 24 + 24` index API is REUSED verbatim from the accepted
`KWModeDiff099` (`half_castAdd`, `half_natAdd`, `sum48_split`).
-/
import PotentialData100
import ModeDifference099

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWExpand100

open Finset

/-! ### The two packed coordinate reads -/

lemma pack_lo (u v : Fin 24 → ℝ) (i : Fin 24) :
    KWPotential100.pack100 u v (Fin.castAdd 24 i) = u i := by
  have hb : (Fin.castAdd 24 i : Fin 48).val < 24 := i.isLt
  simp only [KWPotential100.pack100, if_pos hb, KWModeDiff099.half_castAdd]

lemma pack_hi (u v : Fin 24 → ℝ) (i : Fin 24) :
    KWPotential100.pack100 u v (Fin.natAdd 24 i) = v i := by
  have hv : (Fin.natAdd 24 i : Fin 48).val = 24 + i.val := rfl
  have hb : ¬ (Fin.natAdd 24 i : Fin 48).val < 24 := by omega
  simp only [KWPotential100.pack100, if_neg hb, KWModeDiff099.half_natAdd]

/-! ### (C1) the packed Euclidean square is the frozen mass -/

theorem mass_eq100 (u v : Fin 24 → ℝ) :
    (∑ a : Fin 48, (KWPotential100.pack100 u v a) ^ 2) = KWPotential100.mass100 u v := by
  have hsp : (∑ a : Fin 48, (KWPotential100.pack100 u v a) ^ 2)
      = (∑ i : Fin 24, (KWPotential100.pack100 u v (Fin.castAdd 24 i)) ^ 2)
        + ∑ i : Fin 24, (KWPotential100.pack100 u v (Fin.natAdd 24 i)) ^ 2 :=
    KWModeDiff099.sum48_split (fun a => (KWPotential100.pack100 u v a) ^ 2)
  have e1 : (∑ i : Fin 24, (KWPotential100.pack100 u v (Fin.castAdd 24 i)) ^ 2)
      = ∑ i : Fin 24, (u i) ^ 2 :=
    Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 24))) => by
      rw [pack_lo])
  have e2 : (∑ i : Fin 24, (KWPotential100.pack100 u v (Fin.natAdd 24 i)) ^ 2)
      = ∑ i : Fin 24, (v i) ^ 2 :=
    Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 24))) => by
      rw [pack_hi])
  rw [hsp, e1, e2, KWPotential100.mass100, Finset.sum_add_distrib]


/-! ### The four ACTUAL blocks of `KphysN099` in packed coordinates.

Both cross blocks are kept: `-n S` on the (real,imag) block and `+n S` on the
(imag,real) block.  Nothing is normalised away. -/

lemma K_ll (n h : ℝ) (i j : Fin 24) :
    KWUniform099.KphysN099 n h (Fin.castAdd 24 i) (Fin.castAdd 24 j)
      = KWUniform099.diagN099 n h i j := by
  have ha : (Fin.castAdd 24 i : Fin 48).val < 24 := i.isLt
  have hb : (Fin.castAdd 24 j : Fin 48).val < 24 := j.isLt
  simp only [KWUniform099.KphysN099, if_pos ha, if_pos hb, KWModeDiff099.half_castAdd]

lemma K_lh (n h : ℝ) (i j : Fin 24) :
    KWUniform099.KphysN099 n h (Fin.castAdd 24 i) (Fin.natAdd 24 j)
      = -n * KWPhysK2096.S096 h i j := by
  have ha : (Fin.castAdd 24 i : Fin 48).val < 24 := i.isLt
  have hvj : (Fin.natAdd 24 j : Fin 48).val = 24 + j.val := rfl
  have hb : ¬ (Fin.natAdd 24 j : Fin 48).val < 24 := by omega
  simp only [KWUniform099.KphysN099, if_pos ha, if_neg hb, KWModeDiff099.half_castAdd,
    KWModeDiff099.half_natAdd]

lemma K_hl (n h : ℝ) (i j : Fin 24) :
    KWUniform099.KphysN099 n h (Fin.natAdd 24 i) (Fin.castAdd 24 j)
      = n * KWPhysK2096.S096 h i j := by
  have hvi : (Fin.natAdd 24 i : Fin 48).val = 24 + i.val := rfl
  have ha : ¬ (Fin.natAdd 24 i : Fin 48).val < 24 := by omega
  have hb : (Fin.castAdd 24 j : Fin 48).val < 24 := j.isLt
  simp only [KWUniform099.KphysN099, if_neg ha, if_pos hb, KWModeDiff099.half_natAdd,
    KWModeDiff099.half_castAdd]

lemma K_hh (n h : ℝ) (i j : Fin 24) :
    KWUniform099.KphysN099 n h (Fin.natAdd 24 i) (Fin.natAdd 24 j)
      = KWUniform099.diagN099 n h i j := by
  have hvi : (Fin.natAdd 24 i : Fin 48).val = 24 + i.val := rfl
  have ha : ¬ (Fin.natAdd 24 i : Fin 48).val < 24 := by omega
  have hvj : (Fin.natAdd 24 j : Fin 48).val = 24 + j.val := rfl
  have hb : ¬ (Fin.natAdd 24 j : Fin 48).val < 24 := by omega
  simp only [KWUniform099.KphysN099, if_neg ha, if_neg hb, KWModeDiff099.half_natAdd]

/-! ### Row splits -/

lemma row_lo (n h : ℝ) (u v : Fin 24 → ℝ) (i : Fin 24) :
    (∑ b : Fin 48, KWPotential100.pack100 u v (Fin.castAdd 24 i)
        * KWUniform099.KphysN099 n h (Fin.castAdd 24 i) b
        * KWPotential100.pack100 u v b)
      = (∑ j : Fin 24, u i * KWUniform099.diagN099 n h i j * u j)
        + ∑ j : Fin 24, u i * (-n * KWPhysK2096.S096 h i j) * v j := by
  have hsp : (∑ b : Fin 48, KWPotential100.pack100 u v (Fin.castAdd 24 i)
        * KWUniform099.KphysN099 n h (Fin.castAdd 24 i) b
        * KWPotential100.pack100 u v b)
      = (∑ j : Fin 24, KWPotential100.pack100 u v (Fin.castAdd 24 i)
            * KWUniform099.KphysN099 n h (Fin.castAdd 24 i) (Fin.castAdd 24 j)
            * KWPotential100.pack100 u v (Fin.castAdd 24 j))
        + ∑ j : Fin 24, KWPotential100.pack100 u v (Fin.castAdd 24 i)
            * KWUniform099.KphysN099 n h (Fin.castAdd 24 i) (Fin.natAdd 24 j)
            * KWPotential100.pack100 u v (Fin.natAdd 24 j) :=
    KWModeDiff099.sum48_split (fun b => KWPotential100.pack100 u v (Fin.castAdd 24 i)
      * KWUniform099.KphysN099 n h (Fin.castAdd 24 i) b
      * KWPotential100.pack100 u v b)
  have hll : ∀ j : Fin 24, KWPotential100.pack100 u v (Fin.castAdd 24 i)
        * KWUniform099.KphysN099 n h (Fin.castAdd 24 i) (Fin.castAdd 24 j)
        * KWPotential100.pack100 u v (Fin.castAdd 24 j)
      = u i * KWUniform099.diagN099 n h i j * u j := by
    intro j; simp only [pack_lo, K_ll]
  have hlh : ∀ j : Fin 24, KWPotential100.pack100 u v (Fin.castAdd 24 i)
        * KWUniform099.KphysN099 n h (Fin.castAdd 24 i) (Fin.natAdd 24 j)
        * KWPotential100.pack100 u v (Fin.natAdd 24 j)
      = u i * (-n * KWPhysK2096.S096 h i j) * v j := by
    intro j; simp only [pack_lo, pack_hi, K_lh]
  rw [hsp, Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 24))) => hll j),
    Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 24))) => hlh j)]

lemma row_hi (n h : ℝ) (u v : Fin 24 → ℝ) (i : Fin 24) :
    (∑ b : Fin 48, KWPotential100.pack100 u v (Fin.natAdd 24 i)
        * KWUniform099.KphysN099 n h (Fin.natAdd 24 i) b
        * KWPotential100.pack100 u v b)
      = (∑ j : Fin 24, v i * (n * KWPhysK2096.S096 h i j) * u j)
        + ∑ j : Fin 24, v i * KWUniform099.diagN099 n h i j * v j := by
  have hsp : (∑ b : Fin 48, KWPotential100.pack100 u v (Fin.natAdd 24 i)
        * KWUniform099.KphysN099 n h (Fin.natAdd 24 i) b
        * KWPotential100.pack100 u v b)
      = (∑ j : Fin 24, KWPotential100.pack100 u v (Fin.natAdd 24 i)
            * KWUniform099.KphysN099 n h (Fin.natAdd 24 i) (Fin.castAdd 24 j)
            * KWPotential100.pack100 u v (Fin.castAdd 24 j))
        + ∑ j : Fin 24, KWPotential100.pack100 u v (Fin.natAdd 24 i)
            * KWUniform099.KphysN099 n h (Fin.natAdd 24 i) (Fin.natAdd 24 j)
            * KWPotential100.pack100 u v (Fin.natAdd 24 j) :=
    KWModeDiff099.sum48_split (fun b => KWPotential100.pack100 u v (Fin.natAdd 24 i)
      * KWUniform099.KphysN099 n h (Fin.natAdd 24 i) b
      * KWPotential100.pack100 u v b)
  have hhl : ∀ j : Fin 24, KWPotential100.pack100 u v (Fin.natAdd 24 i)
        * KWUniform099.KphysN099 n h (Fin.natAdd 24 i) (Fin.castAdd 24 j)
        * KWPotential100.pack100 u v (Fin.castAdd 24 j)
      = v i * (n * KWPhysK2096.S096 h i j) * u j := by
    intro j; simp only [pack_lo, pack_hi, K_hl]
  have hhh : ∀ j : Fin 24, KWPotential100.pack100 u v (Fin.natAdd 24 i)
        * KWUniform099.KphysN099 n h (Fin.natAdd 24 i) (Fin.natAdd 24 j)
        * KWPotential100.pack100 u v (Fin.natAdd 24 j)
      = v i * KWUniform099.diagN099 n h i j * v j := by
    intro j; simp only [pack_hi, K_hh]
  rw [hsp, Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 24))) => hhl j),
    Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 24))) => hhh j)]

/-! ### The 2x2 block form of the ACTUAL quadratic form -/

lemma blocks (n h : ℝ) (u v : Fin 24 → ℝ) :
    KWUniform099.physFormN099 n h (KWPotential100.pack100 u v)
      = ((∑ i : Fin 24, ∑ j : Fin 24, u i * KWUniform099.diagN099 n h i j * u j)
          + ∑ i : Fin 24, ∑ j : Fin 24, u i * (-n * KWPhysK2096.S096 h i j) * v j)
        + ((∑ i : Fin 24, ∑ j : Fin 24, v i * (n * KWPhysK2096.S096 h i j) * u j)
          + ∑ i : Fin 24, ∑ j : Fin 24, v i * KWUniform099.diagN099 n h i j * v j) := by
  unfold KWUniform099.physFormN099
  have hsp : (∑ a : Fin 48, ∑ b : Fin 48, KWPotential100.pack100 u v a
        * KWUniform099.KphysN099 n h a b * KWPotential100.pack100 u v b)
      = (∑ i : Fin 24, ∑ b : Fin 48, KWPotential100.pack100 u v (Fin.castAdd 24 i)
            * KWUniform099.KphysN099 n h (Fin.castAdd 24 i) b
            * KWPotential100.pack100 u v b)
        + ∑ i : Fin 24, ∑ b : Fin 48, KWPotential100.pack100 u v (Fin.natAdd 24 i)
            * KWUniform099.KphysN099 n h (Fin.natAdd 24 i) b
            * KWPotential100.pack100 u v b :=
    KWModeDiff099.sum48_split (fun a => ∑ b : Fin 48, KWPotential100.pack100 u v a
      * KWUniform099.KphysN099 n h a b * KWPotential100.pack100 u v b)
  rw [hsp,
    Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 24))) => row_lo n h u v i),
    Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 24))) => row_hi n h u v i),
    Finset.sum_add_distrib, Finset.sum_add_distrib]

/-! ### The diagonal block collapses the Kronecker delta -/

lemma diag_block (n h : ℝ) (w : Fin 24 → ℝ) :
    (∑ i : Fin 24, ∑ j : Fin 24, w i * KWUniform099.diagN099 n h i j * w j)
      = (∑ i : Fin 24, ∑ j : Fin 24, w i * KWPhysK2096.R096 h i j * w j)
        + (n ^ 2 / KWPhysK2096.p096 h + 2) * ∑ i : Fin 24, (w i) ^ 2 := by
  have hrow : ∀ i : Fin 24,
      (∑ j : Fin 24, w i * KWUniform099.diagN099 n h i j * w j)
        = (∑ j : Fin 24, w i * KWPhysK2096.R096 h i j * w j)
          + (n ^ 2 / KWPhysK2096.p096 h + 2) * (w i) ^ 2 := by
    intro i
    have hpt : ∀ j : Fin 24, w i * KWUniform099.diagN099 n h i j * w j
        = w i * KWPhysK2096.R096 h i j * w j
          + (if i = j then (n ^ 2 / KWPhysK2096.p096 h + 2) * (w i * w j) else 0) := by
      intro j
      unfold KWUniform099.diagN099
      by_cases hij : i = j
      · rw [if_pos hij, if_pos hij]; ring
      · rw [if_neg hij, if_neg hij]; ring
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 24))) => hpt j),
      Finset.sum_add_distrib,
      Finset.sum_ite_eq (Finset.univ : Finset (Fin 24)) i
        (fun j => (n ^ 2 / KWPhysK2096.p096 h + 2) * (w i * w j)),
      if_pos (Finset.mem_univ i)]
    ring
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 24))) => hrow i),
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### The two cross blocks add, by skewness, to exactly `2 n (v . S u)` -/

lemma cross_sum (n h : ℝ) (u v : Fin 24 → ℝ)
    (hskew : ∀ i j : Fin 24, KWPhysK2096.S096 h i j = - KWPhysK2096.S096 h j i) :
    (∑ i : Fin 24, ∑ j : Fin 24, u i * (-n * KWPhysK2096.S096 h i j) * v j)
      + (∑ i : Fin 24, ∑ j : Fin 24, v i * (n * KWPhysK2096.S096 h i j) * u j)
      = 2 * n * (∑ i : Fin 24, ∑ j : Fin 24, v i * KWPhysK2096.S096 h i j * u j) := by
  have hA : (∑ i : Fin 24, ∑ j : Fin 24, u i * (-n * KWPhysK2096.S096 h i j) * v j)
      = ∑ i : Fin 24, ∑ j : Fin 24, n * (v j * KWPhysK2096.S096 h j i * u i) :=
    Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 24))) =>
      Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 24))) => by
        rw [hskew i j]; ring))
  have hB : (∑ i : Fin 24, ∑ j : Fin 24, n * (v j * KWPhysK2096.S096 h j i * u i))
      = ∑ i : Fin 24, ∑ j : Fin 24, n * (v i * KWPhysK2096.S096 h i j * u j) :=
    Finset.sum_comm
  have hC : (∑ i : Fin 24, ∑ j : Fin 24, n * (v i * KWPhysK2096.S096 h i j * u j))
      = n * (∑ i : Fin 24, ∑ j : Fin 24, v i * KWPhysK2096.S096 h i j * u j) := by
    simp only [Finset.mul_sum]
  have hD : (∑ i : Fin 24, ∑ j : Fin 24, v i * (n * KWPhysK2096.S096 h i j) * u j)
      = n * (∑ i : Fin 24, ∑ j : Fin 24, v i * KWPhysK2096.S096 h i j * u j) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 24))) =>
      Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin 24))) => by ring))
  rw [hA, hB, hC, hD]
  ring

/-! ### (C2) the final form equality -/

theorem form_eq100 (n h : ℝ) (u v : Fin 24 → ℝ)
    (hskew : ∀ i j : Fin 24, KWPhysK2096.S096 h i j = - KWPhysK2096.S096 h j i) :
    KWPotential100.potential100 n h u v
      = KWUniform099.physFormN099 n h (KWPotential100.pack100 u v) := by
  have hmass : KWPotential100.mass100 u v
      = (∑ i : Fin 24, (u i) ^ 2) + ∑ i : Fin 24, (v i) ^ 2 := by
    rw [KWPotential100.mass100, Finset.sum_add_distrib]
  have hR : (∑ i : Fin 24, ∑ j : Fin 24,
        (u i * KWPhysK2096.R096 h i j * u j + v i * KWPhysK2096.R096 h i j * v j))
      = (∑ i : Fin 24, ∑ j : Fin 24, u i * KWPhysK2096.R096 h i j * u j)
        + ∑ i : Fin 24, ∑ j : Fin 24, v i * KWPhysK2096.R096 h i j * v j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin 24))) =>
      Finset.sum_add_distrib)
  rw [KWPotential100.potential100, hmass, hR, blocks n h u v, diag_block n h u,
    diag_block n h v, ← cross_sum n h u v hskew]
  ring

end KWExpand100
