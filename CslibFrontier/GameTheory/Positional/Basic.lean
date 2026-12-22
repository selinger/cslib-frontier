/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.PerfectInformation
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Positional games: boards and legal moves

In a *positional game* two players alternately claim free cells of a board until every cell is
claimed, and the final board decides the winner. Positional games differ only in that winning rule:
in an avoider-enforcer game, one player must avoid claiming all cells of a given set; in a
Maker-Breaker game, one player must claim all cells of one.

A board (`Cslib.GameTheory.Positional.Board P C`) records for every cell of `C` whether it is free
(`none`) or claimed by a player of `P` (`some p`). A move claims a free cell
(`Cslib.GameTheory.Positional.Board.claim`). The board after a sequence of moves, the first player
claiming the cells at even positions and the second player those at odd positions, is
`Cslib.GameTheory.Positional.Board.ofHistory`.

`Cslib.GameTheory.Positional.game` is a positional game as a two-person game of perfect information
(`Cslib.GameTheory.PerfectInfoGame`) whose moves are the cells: its legal positions are the
sequences of distinct cells, the first player moves at the positions of even length, and a finished
play is won by the first player exactly when the winning rule says so of its final board. On a
finite board every play has at most as many moves as there are cells, so winning strategies are
given by backward induction (`Cslib.GameTheory.Positional.exists_isWinning_iff_canWin`).

## Main definitions

* `Cslib.GameTheory.Positional.Board`: a board.
* `Cslib.GameTheory.Positional.Board.claim`: a player claims a cell.
* `Cslib.GameTheory.Positional.Board.ofHistory`: the board after a sequence of moves.
* `Cslib.GameTheory.Positional.game`: a positional game as a game of perfect information.

## Main results

* `Cslib.GameTheory.Positional.Board.ofHistory_append_singleton`: a move claims a free cell.
* `Cslib.GameTheory.Positional.isOver_game_iff`: a play is over when every cell is claimed.
* `Cslib.GameTheory.Positional.exists_isWinning_iff_canWin`: on a finite board, a player has a
  winning strategy exactly when backward induction over all cells says so.
-/

public section

namespace Cslib.GameTheory.Positional

variable {P C : Type*}

/-- A board: every cell is free (`none`) or claimed by a player (`some p`). -/
abbrev Board (P C : Type*) := C → Option P

namespace Board

variable [DecidableEq C]

/-- The board after the player `p` claims the cell `x`. -/
@[expose] def claim (B : Board P C) (x : C) (p : P) : Board P C := Function.update B x (some p)

/-- The board after the moves `x`: the player `first` claims the cells at even positions of `x`
and the player `second` those at odd positions; the other cells are free. -/
@[expose] def ofHistory (first second : P) (x : List C) : Board P C :=
  fun c => if c ∈ x then some (if Even (x.idxOf c) then first else second) else none

theorem ofHistory_nil (first second : P) :
    ofHistory first second ([] : List C) = fun _ => none := by
  funext c
  simp [ofHistory]

theorem ofHistory_eq_none_iff {first second : P} {x : List C} {c : C} :
    ofHistory first second x c = none ↔ c ∉ x := by
  simp [ofHistory]

/-- A move claims a free cell for the player to move. -/
theorem ofHistory_append_singleton (first second : P) {x : List C} {a : C} (ha : a ∉ x) :
    ofHistory first second (x ++ [a]) =
      (ofHistory first second x).claim a (if Even x.length then first else second) := by
  funext c
  by_cases hc : c = a
  · subst hc
    simp [ofHistory, claim, ha, List.idxOf_append_of_notMem ha, List.idxOf_cons_self]
  · by_cases hcx : c ∈ x
    · simp [ofHistory, claim, hc, hcx, List.idxOf_append_of_mem hcx]
    · simp [ofHistory, claim, hc, hcx]

end Board

/-- The sequences of distinct cells, closed under prefixes. -/
@[expose] def nodupTree (C : Type*) : Descriptive.tree C :=
  ⟨{x | x.Nodup}, fun _ _ h => (List.nodup_append.1 h).1⟩

variable [DecidableEq C]

/-- **A positional game as a game of perfect information.** The moves are the cells, the legal
positions are the sequences of distinct cells, the first player moves at the positions of even
length, and a finished play is won by the first player exactly when `firstWins` holds of its final
board, on which `first` has claimed the cells at even positions and `second` those at odd
positions. -/
@[expose] def game (first second : P) (firstWins : Board P C → Bool) : PerfectInfoGame C where
  tree := nodupTree C
  nil_mem := List.nodup_nil
  turn x := decide (Even x.length)
  winner x := firstWins (Board.ofHistory first second x)

variable {first second : P} {firstWins : Board P C → Bool}

theorem mem_tree_game {x : List C} : x ∈ (game first second firstWins).tree ↔ x.Nodup :=
  Iff.rfl

/-- A play is over when every cell is claimed. -/
theorem isOver_game_iff {x : List C} (hx : x.Nodup) :
    (game first second firstWins).IsOver x ↔ ∀ a, a ∈ x := by
  refine forall_congr' fun a => ?_
  rw [mem_tree_game, List.nodup_append]
  simp [hx]

/-- On a finite board every play has at most as many moves as there are cells. -/
theorem length_le_card [Fintype C] {x : List C} (hx : x ∈ (game first second firstWins).tree) :
    x.length ≤ Fintype.card C :=
  List.Nodup.length_le_card hx

/-- On a finite board, the player `b` has a winning strategy exactly when backward induction over
all cells from the empty board says so. -/
theorem exists_isWinning_iff_canWin [Fintype C] {b : Bool} :
    (∃ σ : (game first second firstWins).Strategy b, σ.IsWinning) ↔
      (game first second firstWins).CanWin b (Fintype.card C) [] :=
  PerfectInfoGame.exists_isWinning_iff_canWin fun _ hx => length_le_card hx

end Cslib.GameTheory.Positional
