/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Positional.Basic

/-!
# Avoider-enforcer games

In an avoider-enforcer game on a board with given *avoider sets* `A j` of cells, the two players,
the *avoider* and the *enforcer*, alternately claim a free cell until every cell is claimed. The
avoider loses (`Cslib.GameTheory.Positional.AvoiderLost`) when they have claimed all cells of one
of the avoider sets, and wins otherwise [Gledel and Oijid, Section 1.2, p. 34:3][GledelOijid2023].
There the avoider moves first; here either player may.

`Cslib.GameTheory.Positional.AvoiderWins A p B` is backward induction over boards: the avoider can
force a win from the board `B` with the player `p` to move. A full board is won by the avoider
unless they have lost; the avoider, to move, needs one free cell after whose claim they can still
force a win; and the enforcer, to move, must leave the avoider able to force a win whichever free
cell they claim.

`Cslib.GameTheory.Positional.avoiderEnforcerGame` is the same game as a positional game of perfect
information (`Cslib.GameTheory.Positional.game`), and
`Cslib.GameTheory.Positional.avoiderWins_iff_exists_isWinning` shows that `AvoiderWins` from the
empty board is the existence of a winning strategy for the avoider: the board-based induction agrees
with backward induction over plays (`Cslib.GameTheory.Positional.avoiderWins_iff_canWin`), and the
number of cells bounds the number of moves.

Boundary cases: on a board without cells the avoider wins unless some avoider set is empty, and an
empty avoider set makes the avoider lose every play.

## Main definitions

* `Cslib.GameTheory.Positional.Role`: the avoider and the enforcer.
* `Cslib.GameTheory.Positional.AvoiderLost`: the avoider has claimed all cells of an avoider set.
* `Cslib.GameTheory.Positional.AvoiderWins`: the avoider can force a win from a board.
* `Cslib.GameTheory.Positional.avoiderEnforcerGame`: the avoider-enforcer game as a game of perfect
  information.

## Main results

* `Cslib.GameTheory.Positional.avoiderWins_iff_of_full`,
  `Cslib.GameTheory.Positional.avoiderWins_avoider_iff`,
  `Cslib.GameTheory.Positional.avoiderWins_enforcer_iff`: the three cases of the induction.
* `Cslib.GameTheory.Positional.avoiderWins_iff_canWin`: the induction over boards agrees with
  backward induction over plays.
* `Cslib.GameTheory.Positional.avoiderWins_iff_exists_isWinning`: the avoider can force a win from
  the empty board exactly when they have a winning strategy.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

public section

namespace Cslib.GameTheory.Positional

/-- The two players of an avoider-enforcer game. -/
inductive Role
  | avoider
  | enforcer
  deriving DecidableEq

/-- The other player. -/
@[expose] def Role.other : Role → Role
  | .avoider => .enforcer
  | .enforcer => .avoider

/-- The player to move after `n` moves when `first` moves first. -/
@[expose] def Role.turn (first : Role) (n : ℕ) : Role := if Even n then first else first.other

@[simp] theorem Role.other_other (p : Role) : p.other.other = p := by
  cases p <;> rfl

theorem Role.turn_succ (first : Role) (n : ℕ) : first.turn (n + 1) = (first.turn n).other := by
  by_cases h : Even n <;> simp [Role.turn, h, Nat.even_add_one]

variable {C J : Type*} [DecidableEq C]

/-- The avoider has lost on the board `B` when they have claimed all cells of an avoider set. -/
@[expose] def AvoiderLost (A : J → Finset C) (B : Board Role C) : Prop :=
  ∃ j, ∀ x ∈ A j, B x = some .avoider

instance [Fintype J] (A : J → Finset C) (B : Board Role C) : Decidable (AvoiderLost A B) := by
  unfold AvoiderLost
  infer_instance

/-- `AvoiderWins A p B`: in the avoider-enforcer game with avoider sets `A j`, the avoider can force
a win from the board `B` with the player `p` to move. -/
inductive AvoiderWins (A : J → Finset C) : Role → Board Role C → Prop
  /-- A full board is won by the avoider unless they have lost. -/
  | done {p : Role} {B : Board Role C} :
      (∀ x, B x ≠ none) → ¬ AvoiderLost A B → AvoiderWins A p B
  /-- The avoider claims a free cell after which they can still force a win. -/
  | avoider {B : Board Role C} (x : C) :
      B x = none → AvoiderWins A .enforcer (B.claim x .avoider) → AvoiderWins A .avoider B
  /-- Whichever free cell the enforcer claims, the avoider can still force a win. -/
  | enforcer {B : Board Role C} :
      (∃ x, B x = none) →
        (∀ x, B x = none → AvoiderWins A .avoider (B.claim x .enforcer)) →
          AvoiderWins A .enforcer B

variable {A : J → Finset C} {B : Board Role C}

/-- On a full board, the avoider wins unless they have lost. -/
theorem avoiderWins_iff_of_full {p : Role} (hB : ∀ x, B x ≠ none) :
    AvoiderWins A p B ↔ ¬ AvoiderLost A B := by
  refine ⟨fun h => ?_, .done hB⟩
  cases h with
  | done _ h => exact h
  | avoider x hx _ => exact absurd hx (hB x)
  | enforcer hne _ =>
    obtain ⟨x, hx⟩ := hne
    exact absurd hx (hB x)

/-- The avoider, to move on a board with a free cell, wins when some claim lets them still force a
win. -/
theorem avoiderWins_avoider_iff (hB : ∃ x, B x = none) :
    AvoiderWins A .avoider B ↔ ∃ x, B x = none ∧ AvoiderWins A .enforcer (B.claim x .avoider) := by
  refine ⟨fun h => ?_, fun ⟨x, hx, h⟩ => .avoider x hx h⟩
  cases h with
  | done hB' _ =>
    obtain ⟨x, hx⟩ := hB
    exact absurd hx (hB' x)
  | avoider x hx h => exact ⟨x, hx, h⟩

/-- The enforcer, to move on a board with a free cell, loses when every claim lets the avoider still
force a win. -/
theorem avoiderWins_enforcer_iff (hB : ∃ x, B x = none) :
    AvoiderWins A .enforcer B ↔
      ∀ x, B x = none → AvoiderWins A .avoider (B.claim x .enforcer) := by
  refine ⟨fun h => ?_, .enforcer hB⟩
  cases h with
  | done hB' _ =>
    obtain ⟨x, hx⟩ := hB
    exact absurd hx (hB' x)
  | enforcer _ h => exact h

/-- **The avoider-enforcer game as a game of perfect information**, the player `first` moving
first: a finished play is won by the first player (`true`) when they are the avoider and the avoider
has not lost, or the enforcer and the avoider has lost. -/
@[expose] def avoiderEnforcerGame [Fintype J] (A : J → Finset C) (first : Role) :
    PerfectInfoGame C :=
  game first first.other fun B => decide (¬ AvoiderLost A B) == (first == .avoider)

private theorem beq_eq_right_iff (d f : Bool) : (d == f) = f ↔ d = true := by
  cases d <;> cases f <;> simp

/-- **Backward induction over boards agrees with backward induction over plays**: after the
distinct moves `x`, with at most `k` moves left, the avoider can force a win from the board of `x`
exactly when the avoider, as a player of `avoiderEnforcerGame`, can force a win from `x` in `k`
moves. -/
theorem avoiderWins_iff_canWin [Fintype C] [Fintype J] (first : Role) :
    ∀ (k : ℕ) (x : List C), x.Nodup → Fintype.card C ≤ x.length + k →
      (AvoiderWins A (first.turn x.length) (Board.ofHistory first first.other x) ↔
        (avoiderEnforcerGame A first).CanWin (first == .avoider) k x) := by
  have hnd : ∀ {x : List C} {a : C}, x.Nodup → ((x ++ [a]).Nodup ↔ a ∉ x) := fun hx => by
    rw [← List.concat_eq_append, List.nodup_concat]
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hfull : ∀ {x : List C}, (∀ a, a ∈ x) →
      ∀ c, Board.ofHistory first first.other x c ≠ none := fun h c =>
    fun hc => Board.ofHistory_eq_none_iff.1 hc (h c)
  have hwin : ∀ x : List C, (avoiderEnforcerGame A first).winner x = (first == .avoider) ↔
      ¬ AvoiderLost A (Board.ofHistory first first.other x) := fun x => by
    simp only [avoiderEnforcerGame, game, beq_eq_right_iff, decide_eq_true_eq]
  intro k
  induction k with
  | zero =>
    intro x hx hk
    have hall : ∀ a, a ∈ x := fun a => by
      by_contra ha
      have := (List.nodup_cons.2 ⟨ha, hx⟩).length_le_card
      simp only [List.length_cons] at this
      omega
    rw [avoiderWins_iff_of_full (hfull hall), ← hwin]
    rfl
  | succ k ih =>
    intro x hx hk
    by_cases hall : ∀ a, a ∈ x
    · have hO : (avoiderEnforcerGame A first).IsOver x := (isOver_game_iff hx).2 hall
      rw [PerfectInfoGame.canWin_iff_of_isOver hO,
        avoiderWins_iff_of_full (hfull hall), hwin]
    have hO : ¬ (avoiderEnforcerGame A first).IsOver x := fun h =>
      hall ((isOver_game_iff hx).1 h)
    obtain ⟨c, hc⟩ := not_forall.1 hall
    have hfree : ∃ c, Board.ofHistory first first.other x c = none :=
      ⟨c, Board.ofHistory_eq_none_iff.2 hc⟩
    have hstep : ∀ a, a ∉ x →
        (AvoiderWins A (first.turn x.length).other
            ((Board.ofHistory first first.other x).claim a (first.turn x.length)) ↔
          (avoiderEnforcerGame A first).CanWin (first == .avoider) k (x ++ [a])) := fun a ha => by
      have hlen : Fintype.card C ≤ (x ++ [a]).length + k := by
        rw [List.length_append, List.length_singleton]
        omega
      have := ih (x ++ [a]) ((hnd hx).2 ha) hlen
      rwa [List.length_append, List.length_singleton, Role.turn_succ,
        Board.ofHistory_append_singleton _ _ ha] at this
    have hturn : (avoiderEnforcerGame A first).turn x = (first == .avoider) ↔
        first.turn x.length = .avoider := by
      simp only [avoiderEnforcerGame, game, Role.turn]
      by_cases h : Even x.length <;> cases first <;> simp [h, Role.other]
    simp only [PerfectInfoGame.CanWin, hO, false_implies, true_and, not_false_eq_true,
      forall_const]
    cases hrole : first.turn x.length with
    | avoider =>
      rw [ite_eq_left (hturn.2 hrole), avoiderWins_avoider_iff hfree]
      constructor
      · rintro ⟨a, ha, h⟩
        have ha' := Board.ofHistory_eq_none_iff.1 ha
        refine ⟨a, (hnd hx).2 ha', (hstep a ha').1 ?_⟩
        rwa [hrole]
      · rintro ⟨a, ha, h⟩
        have ha' := (hnd hx).1 ha
        refine ⟨a, Board.ofHistory_eq_none_iff.2 ha', ?_⟩
        have := (hstep a ha').2 h
        rwa [hrole] at this
    | enforcer =>
      rw [ite_eq_right (fun h => by simp [hturn.1 h] at hrole), avoiderWins_enforcer_iff hfree]
      constructor
      · intro h a ha
        have ha' := (hnd hx).1 ha
        refine (hstep a ha').1 ?_
        rw [hrole]
        exact h a (Board.ofHistory_eq_none_iff.2 ha')
      · intro h a ha
        have ha' := Board.ofHistory_eq_none_iff.1 ha
        have := (hstep a ha').2 (h a ((hnd hx).2 ha'))
        rwa [hrole] at this

/-- **The avoider can force a win from the empty board exactly when they have a winning
strategy** in `avoiderEnforcerGame`, in which the avoider is the first player (`true`) exactly when
`first` is the avoider. -/
theorem avoiderWins_iff_exists_isWinning [Finite C] [Fintype J] (first : Role) :
    AvoiderWins A first (fun _ => none) ↔
      ∃ σ : (avoiderEnforcerGame A first).Strategy (first == .avoider), σ.IsWinning := by
  have := Fintype.ofFinite C
  rw [avoiderEnforcerGame, exists_isWinning_iff_canWin, ← avoiderEnforcerGame,
    ← avoiderWins_iff_canWin first _ [] List.nodup_nil (by simp)]
  simp [Role.turn, Board.ofHistory_nil]

end Cslib.GameTheory.Positional
