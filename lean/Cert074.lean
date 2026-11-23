/- oneshot-074 final certificate theorems. For n = 2, 3 and each block g of the 8 blocks of
   Q_n(z) = 4 z^2 (1-z^2)^2 k^2 rho(R_n(h) - I) (zero cross-block entries, checked by tools/gen074.py),
   Q_n<n>g<g> = 4 * (block g of Q_n) is positive semidefinite for every z in [0, 1].
   Data: riccati-certificate-n2-c1.json sha256 391b2ace16e99c76283180b3510120e578c10a93453d5eb7f608117757d70a53,
         riccati-certificate-n3-c1.json sha256 1634f5fab3550efd5963bd06f346658234978635e4fa262116d16f763498c8e5. -/
import K074n2g0
import K074n2g1
import K074n2g2
import K074n2g3
import K074n2g4
import K074n2g5
import K074n2g6
import K074n2g7
import K074n3g0
import K074n3g1
import K074n3g2
import K074n3g3
import K074n3g4
import K074n3g5
import K074n3g6
import K074n3g7
namespace B074
open B557

def certShaN2 : String := "391b2ace16e99c76283180b3510120e578c10a93453d5eb7f608117757d70a53"

def certShaN3 : String := "1634f5fab3550efd5963bd06f346658234978635e4fa262116d16f763498c8e5"

theorem cert074n2 :
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 8 → ℝ,
      0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, pev (pget Q_n2g0 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 10 → ℝ,
      0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, pev (pget Q_n2g1 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 10 → ℝ,
      0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, pev (pget Q_n2g2 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 8 → ℝ,
      0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, pev (pget Q_n2g3 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 2 → ℝ,
      0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, pev (pget Q_n2g4 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 4 → ℝ,
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, pev (pget Q_n2g5 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 4 → ℝ,
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, pev (pget Q_n2g6 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 2 → ℝ,
      0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, pev (pget Q_n2g7 i j) z * x i * x j) :=
  ⟨pos_n2g0, pos_n2g1, pos_n2g2, pos_n2g3, pos_n2g4, pos_n2g5, pos_n2g6, pos_n2g7⟩

theorem cert074n3 :
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 8 → ℝ,
      0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, pev (pget Q_n3g0 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 10 → ℝ,
      0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, pev (pget Q_n3g1 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 10 → ℝ,
      0 ≤ ∑ i : Fin 10, ∑ j : Fin 10, pev (pget Q_n3g2 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 8 → ℝ,
      0 ≤ ∑ i : Fin 8, ∑ j : Fin 8, pev (pget Q_n3g3 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 2 → ℝ,
      0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, pev (pget Q_n3g4 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 4 → ℝ,
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, pev (pget Q_n3g5 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 4 → ℝ,
      0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, pev (pget Q_n3g6 i j) z * x i * x j) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 → ∀ x : Fin 2 → ℝ,
      0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, pev (pget Q_n3g7 i j) z * x i * x j) :=
  ⟨pos_n3g0, pos_n3g1, pos_n3g2, pos_n3g3, pos_n3g4, pos_n3g5, pos_n3g6, pos_n3g7⟩

end B074
