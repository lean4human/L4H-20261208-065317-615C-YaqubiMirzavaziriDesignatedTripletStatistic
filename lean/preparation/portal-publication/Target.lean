import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic

/- The marked-partition and tuple definitions are adapted from TrureTuring
(Apache-2.0), D5/S3/Combinatorics/Partitions/DesignatedSummands.lean at
d49d568a7ca457829398abfb5c1d430377f275e1. Their names are localized below. -/

/-- One choice of an actual occurrence for each distinct part size. -/
def DesignatedTriplet.MarkedPartition (n : ℕ) :=
  Σ p : n.Partition, (i : p.parts.toFinset) → Fin (p.parts.count i.1)

/-- Ordered marked partitions whose component sizes sum to `n`. -/
def DesignatedTriplet.MarkedTuple (k n : ℕ) :=
  Σ sizes : (Finset.range k).finsuppAntidiag n,
    (i : Finset.range k) → DesignatedTriplet.MarkedPartition (sizes.1 i.1)

/-- Yaqubi–Mirzavaziri Problem 6.5 in the paper's range, with a cyclic
bijection advancing the natural-valued statistic by one modulo three. -/
def wishpool_target_prop : Prop :=
  ∀ j n : ℕ, 1 ≤ j →
    let T := DesignatedTriplet.MarkedTuple (3 * j + 1) (3 * n + 2)
    ∃ (statistic : T → ℕ) (rotate : Equiv.Perm T),
      (∀ x, rotate (rotate (rotate x)) = x) ∧
      (∀ x, (statistic (rotate x) : ZMod 3) = (statistic x : ZMod 3) + 1) ∧
      ∀ a b : ZMod 3,
        Nat.card {x : T // (statistic x : ZMod 3) = a} =
        Nat.card {x : T // (statistic x : ZMod 3) = b}
