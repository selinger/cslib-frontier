/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Moves as blocks of single-bit moves

A game whose moves choose among at most `B` options can be played as a game of single-bit moves
(`Cslib.Complexity.Alternation`), as in the characterization of `PSPACE` through games of
single-bit moves (`Cslib.Complexity.IsGameVerifier.mem_PSPACE`): each move is a block of `2 * B`
single-bit moves, alternately chosen by the existential and the universal player. The bits of the
player to move in the block (`Cslib.Complexity.MoveBlocks.moverBits`: the moves at even positions
for the first player, at odd positions for the second) name the index of the option chosen, as the
position of their first `true` bit (`Cslib.Complexity.MoveBlocks.choice`), and the other player's
bits in the block do not matter (`Cslib.Complexity.MoveBlocks.alternation_moverBits_true`,
`Cslib.Complexity.MoveBlocks.alternation_moverBits_false`). A play of `R` moves reads the first
`R` blocks (`Cslib.Complexity.MoveBlocks.blocks`).

These blocks are shared by the proofs that Generalized Geography, and games of perfect information
with computable rules (`Cslib.Complexity.GameFamily`), are in `PSPACE`.

## Main definitions

* `Cslib.Complexity.MoveBlocks.moverBits`, `Cslib.Complexity.MoveBlocks.choice`: the bits of a move
  and the option they name.
* `Cslib.Complexity.MoveBlocks.indicator`: the bits naming an option.
* `Cslib.Complexity.MoveBlocks.blocks`: the blocks of a play.

## Main results

* `Cslib.Complexity.MoveBlocks.alternation_moverBits_true`,
  `Cslib.Complexity.MoveBlocks.alternation_moverBits_false`: the other player's bits in a block do
  not matter.
* `Cslib.Complexity.MoveBlocks.choice_indicator`: every option is named by some bits.
* `Cslib.Complexity.MoveBlocks.computableInPolyTime_moverBits`: the bits of a move are
  polynomial-time.
-/

@[expose] public section

namespace Cslib.Complexity

namespace MoveBlocks

open Turing.MultiTapeTM

/-! ### The bits of a move -/

/-- The bits of the player to move in the first block of `2 * B` single-bit moves: the moves at
even positions for the first player (`first = true`), at odd positions for the second. -/
def moverBits (B : ℕ) (first : Bool) (z : List Bool) : List Bool :=
  (List.range B).map fun j => z.getD (2 * j + if first then 0 else 1) false

@[simp]
theorem length_moverBits (B : ℕ) (first : Bool) (z : List Bool) :
    (moverBits B first z).length = B := by
  simp [moverBits]

private theorem moverBits_cons_cons (B : ℕ) (first b c : Bool) (z : List Bool) :
    moverBits (B + 1) first (b :: c :: z) = (if first then b else c) :: moverBits B first z := by
  simp only [moverBits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · cases first <;> rfl
  · refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    rw [show 2 * (j + 1) + (if first then 0 else 1) = 2 * j + (if first then 0 else 1) + 1 + 1 by
      ring, List.getD_cons_succ, List.getD_cons_succ]

/-- Only the first block is read. -/
theorem moverBits_take (B : ℕ) (first : Bool) (z : List Bool) :
    moverBits B first (z.take (2 * B)) = moverBits B first z := by
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_take_of_lt (by split <;> omega)]

private theorem alternation_moverBits_succ {ns : List ℕ} {B : ℕ} {first b c : Bool}
    {F : List Bool → List Bool → Prop} :
    Alternation true (List.replicate (2 * B) 1 ++ ns)
      (fun v => F (moverBits (B + 1) first (b :: c :: v)) ((b :: c :: v).drop (2 * B + 1 + 1))) ↔
      Alternation true (List.replicate (2 * B) 1 ++ ns)
        (fun v => F ((if first then b else c) :: moverBits B first v) (v.drop (2 * B))) :=
  alternation_congr fun v => by
    rw [moverBits_cons_cons]
    rfl

/-- **A move of the first player**: in a block of `2 * B` single-bit moves, if only the bits at
even positions matter, the universal player's moves are vacuous and the existential player chooses
the `B` bits. -/
theorem alternation_moverBits_true {ns : List ℕ} :
    ∀ {B : ℕ} {F : List Bool → List Bool → Prop},
      Alternation true (List.replicate (2 * B) 1 ++ ns)
          (fun z => F (moverBits B true z) (z.drop (2 * B))) ↔
        ∃ x : List Bool, x.length = B ∧ Alternation true ns (F x)
  | 0, _ => by simp [moverBits, List.length_eq_zero_iff]
  | B + 1, F => by
    have ih (b : Bool) := alternation_moverBits_true (ns := ns) (B := B)
      (F := fun x r => F (b :: x) r)
    rw [show 2 * (B + 1) = 2 * B + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, alternation_true_one_cons, alternation_false_one_cons,
      alternation_moverBits_succ, ite_true, ih, forall_const]
    exact ⟨fun ⟨b, x, hx, h⟩ => ⟨b :: x, by simp [hx], h⟩, fun ⟨x, hx, h⟩ => by
      obtain ⟨b, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
      exact ⟨b, x, by simpa using hx, h⟩⟩

/-- **A move of the second player**: in a block of `2 * B` single-bit moves, if only the bits at
odd positions matter, the existential player's moves are vacuous and the universal player chooses
the `B` bits. -/
theorem alternation_moverBits_false {ns : List ℕ} :
    ∀ {B : ℕ} {F : List Bool → List Bool → Prop},
      Alternation true (List.replicate (2 * B) 1 ++ ns)
          (fun z => F (moverBits B false z) (z.drop (2 * B))) ↔
        ∀ y : List Bool, y.length = B → Alternation true ns (F y)
  | 0, _ => by simp [moverBits, List.length_eq_zero_iff]
  | B + 1, F => by
    have ih (c : Bool) := alternation_moverBits_false (ns := ns) (B := B)
      (F := fun y r => F (c :: y) r)
    rw [show 2 * (B + 1) = 2 * B + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, alternation_true_one_cons, alternation_false_one_cons,
      alternation_moverBits_succ, Bool.false_eq_true, ↓reduceIte, ih, exists_const]
    exact ⟨fun h x hx => by
        obtain ⟨b, x, rfl⟩ := List.exists_cons_of_length_eq_add_one hx
        exact h b x (by simpa using hx),
      fun h b x hx => h (b :: x) (by simp [hx])⟩

/-! ### Choosing an option -/

/-- The index of the option named by the bits of a move: the position of their first `true` bit. -/
def choice (bits : List Bool) : ℕ := bits.idxOf true

/-- The bits naming the option of index `i` among `B`. -/
def indicator (B i : ℕ) : List Bool :=
  List.replicate i false ++ true :: List.replicate (B - i - 1) false

theorem length_indicator {B i : ℕ} (h : i < B) : (indicator B i).length = B := by
  simp only [indicator, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem choice_indicator (B i : ℕ) : choice (indicator B i) = i := by
  rw [choice, indicator, List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self]
  simp
/-! ### Blocks of a play -/

/-- The first `R` blocks of `2 * B` single-bit moves. -/
def blocks (B R : ℕ) (z : List Bool) : List (List Bool) :=
  (List.range R).map fun r => (z.drop (2 * B * r)).take (2 * B)

theorem blocks_succ (B R : ℕ) (z : List Bool) :
    blocks B (R + 1) z = z.take (2 * B) :: blocks B R (z.drop (2 * B)) := by
  simp only [blocks, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
    List.drop_zero]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.drop_drop, Nat.succ_eq_add_one]
  congr 2
  ring

/-- The blocks only read their moves. -/
theorem blocks_take (B R : ℕ) (z : List Bool) :
    blocks B R (z.take (2 * B * R)) = blocks B R z := by
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hr
  rw [List.drop_take, List.take_take]
  congr 1
  have : 2 * B * r + 2 * B ≤ 2 * B * R := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hr
  omega

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The bits of a move are polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_moverBits {B : γ → ℕ} {first : γ → Bool}
    {z : γ → List Bool} (hB : ComputableInPolyTime B encIn encUnary)
    (hfirst : ComputableInPolyTime first encIn encBool)
    (hz : ComputableInPolyTime z encIn encBits) :
    ComputableInPolyTime (fun x => moverBits (B x) (first x) (z x)) encIn
      (encList encBool) := by
  unfold moverBits
  fun_prop

end PolyTime

end MoveBlocks

end Cslib.Complexity
