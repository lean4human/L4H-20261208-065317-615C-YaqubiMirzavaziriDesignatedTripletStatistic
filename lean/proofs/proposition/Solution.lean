-- trureturing-ref: d49d568a7ca457829398abfb5c1d430377f275e1
import Target
import D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle

open D5.S3.Combinatorics.Partitions.DesignatedSummandRotation.YaqubiMirzavaziriThreeCycle
  (result rotate statistic)
open D5.S3.Combinatorics.Partitions.DesignatedSummands (MarkedTuple)

private theorem designatedTriplet_witnesses (j n : ℕ) :
    let T := MarkedTuple (3 * j + 1) (3 * n + 2)
    ∃ (s : T → ℕ) (r : Equiv.Perm T),
      (∀ x, r (r (r x)) = x) ∧
      (∀ x, (s (r x) : ZMod 3) = (s x : ZMod 3) + 1) ∧
      ∀ a b : ZMod 3,
        Nat.card {x : T // (s x : ZMod 3) = a} =
        Nat.card {x : T // (s x : ZMod 3) = b} := by
  obtain ⟨cube, shift, fibers⟩ := result j n
  refine ⟨@statistic j (3 * n + 2), @rotate j (3 * n + 2), cube, shift, ?_⟩
  intro a b
  simpa only [Nat.card_eq_fintype_card] using fibers a b

theorem wishpool_solution : wishpool_target_prop :=
  fun j n _ => designatedTriplet_witnesses j n
