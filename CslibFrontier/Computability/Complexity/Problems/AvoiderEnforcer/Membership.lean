/-
Copyright (c) 2026 Peter Selinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Selinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.AvoiderEnforcer.Basic
public import CslibFrontier.Computability.Complexity.Classes.Alternation.MoveBlocks
public import CslibFrontier.Computability.Complexity.Classes.Alternation.TQBF
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The avoider-enforcer problem is in `PSPACE`

Every play of an avoider-enforcer game claims a new cell, so it has at most as many moves as there
are cells, and the problem is in `PSPACE` by the characterization of `PSPACE` through games of
single-bit moves (`Cslib.Complexity.IsGameVerifier.mem_PSPACE`). On an instance with `B` cell
entries, a move is a block of `2 * B` single-bit moves; the bits of the player to move
(`Cslib.Complexity.MoveBlocks.moverBits`) name the index of the cell entry they claim, as the
position of their first `true` bit (`Cslib.Complexity.MoveBlocks.choice`). A move
naming a cell that is not free loses (`Cslib.Complexity.AvoiderEnforcer.legal`).

A play is replayed (`Cslib.Complexity.AvoiderEnforcer.step`) from the free cells and the avoider's
cells, as lists of numbers, which describe a board (`Cslib.Complexity.AvoiderEnforcer.board`); when
no cell is free, the avoider wins exactly when they have not claimed all cells of an avoider set
(`Cslib.Complexity.AvoiderEnforcer.lost`). The winning condition
(`Cslib.Complexity.AvoiderEnforcer.verifier`) replays one more block than there are cell entries,
and the existential player wins the game of single-bit moves exactly when the avoider can force a
win (`Cslib.Complexity.AvoiderEnforcer.alternation_foldl_step`).

## Main definitions

* `Cslib.Complexity.AvoiderEnforcer.board`: the board of the free cells and the avoider's cells.
* `Cslib.Complexity.AvoiderEnforcer.legal`: a legal move.
* `Cslib.Complexity.AvoiderEnforcer.step`, `Cslib.Complexity.AvoiderEnforcer.verifier`: the replay
  of a play.

## Main results

* `Cslib.Complexity.AvoiderEnforcer.alternation_foldl_step`: the game of single-bit moves is the
  avoider-enforcer game.
* `Cslib.Complexity.AvoiderEnforcer.isGameVerifier_verifier`: the replay is a game verifier of the
  avoider-enforcer problem.
* `Cslib.Complexity.AvoiderEnforcer.computableInPolyTime_verifier`: the replay is polynomial-time.
* `Cslib.Complexity.AvoiderEnforcer_mem_PSPACE`: the avoider-enforcer problem is in `PSPACE`.

## References

* [V. Gledel and N. Oijid, *Avoidance games are PSPACE-complete*][GledelOijid2023]
-/

@[expose] public section

namespace Cslib.Complexity

namespace AvoiderEnforcer

open Turing.MultiTapeTM GameTheory.Positional
open MoveBlocks

variable (x : AvoiderEnforcerInstance)

/-! ### Boards as lists -/

/-- The cell entry of index `i`. -/
def cell (i : ℕ) : ℕ := x.cells.getD i 0

/-- The avoider, holding the cells `M`, has claimed all cells of an avoider set. -/
def lost (M : List ℕ) : Bool :=
  x.sets.any fun s => s.all fun c => !decide (c ∈ x.cells) || decide (c ∈ M)

/-- Claiming the cell entry of index `i` is legal: it is a free cell. -/
def legal (free : List ℕ) (i : ℕ) : Bool :=
  decide (i < x.cells.length) && decide (cell x i ∈ free)

/-- The avoider's cells `M` together with `v`, as a sublist of the cell entries. -/
def addCell (M : List ℕ) (v : ℕ) : List ℕ := x.cells.filter fun c => decide (c ∈ M) || c == v

/-- The player to move, `true` for the avoider. -/
def role (first : Bool) : Role := if first then .avoider else .enforcer

/-- The board on which the cells `free` are free, the avoider has claimed the other cells of `M`,
and the enforcer the remaining cells. -/
def board (free M : List ℕ) : Board Role {v // v ∈ x.cells} :=
  fun v => if v.val ∈ free then none else if v.val ∈ M then some .avoider else some .enforcer

variable {x}

theorem board_eq_none_iff {free M : List ℕ} {v : {v // v ∈ x.cells}} :
    board x free M v = none ↔ v.val ∈ free := by
  unfold board
  split_ifs <;> simp_all

/-- The avoider claims the free cell `v`. -/
theorem board_claim_avoider {free M : List ℕ} {v : ℕ} (hv : v ∈ x.cells) :
    board x (free.filter (· != v)) (addCell x M v) = (board x free M).claim ⟨v, hv⟩ .avoider := by
  funext w
  by_cases hw : w.val = v
  · obtain rfl : w = ⟨v, hv⟩ := Subtype.ext hw
    simp [board, Board.claim, addCell, hv]
  · have hw' : w ≠ ⟨v, hv⟩ := fun h => hw (congrArg Subtype.val h)
    simp [board, Board.claim, Function.update_of_ne hw', addCell, hw, w.property]

/-- The enforcer claims the free cell `v`, which the avoider has not claimed. -/
theorem board_claim_enforcer {free M : List ℕ} {v : ℕ} (hv : v ∈ x.cells) (hvM : v ∉ M) :
    board x (free.filter (· != v)) M = (board x free M).claim ⟨v, hv⟩ .enforcer := by
  funext w
  by_cases hw : w.val = v
  · obtain rfl : w = ⟨v, hv⟩ := Subtype.ext hw
    simp [board, Board.claim, hvM]
  · have hw' : w ≠ ⟨v, hv⟩ := fun h => hw (congrArg Subtype.val h)
    simp [board, Board.claim, Function.update_of_ne hw', hw]

theorem lost_iff {M : List ℕ} : lost x M = true ↔ AvoiderLost x.avoiderSets (board x [] M) := by
  have hb (v : {v // v ∈ x.cells}) : board x [] M v = some .avoider ↔ v.val ∈ M := by
    unfold board
    split_ifs <;> simp_all
  simp only [AvoiderLost, hb, lost, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    refine ⟨⟨j, hj⟩, fun v hv => ?_⟩
    simp only [AvoiderEnforcerInstance.avoiderSets, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    exact (h v.val hv).resolve_left (not_not.2 v.property)
  · rintro ⟨j, hj⟩
    refine ⟨_, List.getElem_mem j.isLt, fun c hc => ?_⟩
    by_cases hcc : c ∈ x.cells
    · exact Or.inr (hj ⟨c, hcc⟩ (by simp [AvoiderEnforcerInstance.avoiderSets, hc]))
    · exact Or.inl hcc

/-! ### Moves named by bits -/

theorem legal_eq_true_iff {free : List ℕ} {i : ℕ} :
    legal x free i = true ↔ ∃ h : i < x.cells.length, x.cells[i] ∈ free := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, h⟩
    have hc : cell x i = x.cells[i] := List.getD_eq_getElem _ _ hi
    exact ⟨hi, hc ▸ h⟩
  · rintro ⟨hi, h⟩
    have hc : cell x i = x.cells[i] := List.getD_eq_getElem _ _ hi
    exact ⟨hi, hc ▸ h⟩

/-- **The legal bits of the avoider are their moves.** -/
theorem exists_legal_iff {free : List ℕ} {R : ℕ → Prop} :
    (∃ bits : List Bool, bits.length = x.cells.length ∧ legal x free (choice bits) = true ∧
        R (cell x (choice bits))) ↔ ∃ v ∈ x.cells, v ∈ free ∧ R v := by
  constructor
  · rintro ⟨bits, -, hl, hR⟩
    obtain ⟨hi, hf⟩ := legal_eq_true_iff.1 hl
    rw [cell, List.getD_eq_getElem _ _ hi] at hR
    exact ⟨_, List.getElem_mem hi, hf, hR⟩
  · rintro ⟨v, hv, hf, hR⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    refine ⟨indicator x.cells.length i, length_indicator hi, ?_, ?_⟩
    · rw [choice_indicator]
      exact legal_eq_true_iff.2 ⟨hi, hf⟩
    · rwa [choice_indicator, cell, List.getD_eq_getElem _ _ hi]

/-- **The legal bits of the enforcer are their moves.** -/
theorem forall_legal_iff {free : List ℕ} {R : ℕ → Prop} :
    (∀ bits : List Bool, bits.length = x.cells.length → legal x free (choice bits) = true →
        R (cell x (choice bits))) ↔ ∀ v ∈ x.cells, v ∈ free → R v := by
  have h := not_iff_not.mpr (exists_legal_iff (x := x) (free := free) (R := fun v => ¬R v))
  simpa only [not_exists, not_and, Classical.not_not] using h

/-! ### Replaying a play -/

/-- A play: its outcome once it is over (`some true` when the avoider has won), whether the avoider
is to move, the free cells, and the avoider's cells. -/
abbrev Play : Type := Option Bool × Bool × List ℕ × List ℕ

variable (x) in
/-- The play after a move by the bits `bits` of the player to move: if no cell is free, the play is
over; otherwise the cell they name is claimed if it is free, and otherwise the player to move
loses. -/
def next (first : Bool) (free M : List ℕ) (bits : List Bool) : Play :=
  if free.isEmpty then (some !lost x M, first, free, M)
  else if legal x free (choice bits) then
    (none, !first, free.filter (· != cell x (choice bits)),
      if first then addCell x M (cell x (choice bits)) else M)
  else (some !first, first, free, M)

variable (x) in
/-- **One block of single-bit moves**: a play that is over stays over, and otherwise the player to
move moves by their bits in the block. -/
def step (B : ℕ) (st : Play) (block : List Bool) : Play :=
  if st.1.isSome then st else next x st.2.1 st.2.2.1 st.2.2.2 (moverBits B st.2.1 block)

private theorem foldl_step_some (B : ℕ) (b : Bool) (rest : Bool × List ℕ × List ℕ) :
    ∀ bs : List (List Bool), bs.foldl (step x B) (some b, rest) = (some b, rest)
  | [] => rfl
  | _ :: bs => by
    simp only [List.foldl_cons, step, Option.isSome_some, ↓reduceIte]
    exact foldl_step_some B b rest bs

/-- **The game of single-bit moves is the avoider-enforcer game**: from a board with fewer than `r`
free cells, the existential player wins the game of `r` blocks of `2 * B` single-bit moves, `B` the
number of cell entries, exactly when the avoider can force a win. -/
theorem alternation_foldl_step :
    ∀ (r : ℕ) (first : Bool) (free M : List ℕ), (∀ y ∈ free, y ∈ x.cells) →
      (∀ y ∈ free, y ∉ M) → free.toFinset.card < r →
      (Alternation true (List.replicate (2 * x.cells.length * r) 1) (fun z =>
          ((blocks x.cells.length r z).foldl (step x x.cells.length)
            (none, first, free, M)).1.getD false = true) ↔
        AvoiderWins x.avoiderSets (role first) (board x free M))
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, first, free, M, hf, hd, hr => by
    set B := x.cells.length
    have hP (z : List Bool) :
        ((blocks B (r + 1) z).foldl (step x B) (none, first, free, M)).1.getD false = true ↔
          ((blocks B r (z.drop (2 * B))).foldl (step x B)
            (next x first free M (moverBits B first z))).1.getD false = true := by
      simp only [blocks_succ, List.foldl_cons, step, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, moverBits_take]
    rw [show 2 * B * (r + 1) = 2 * B + 2 * B * r by ring, List.replicate_add,
      alternation_congr hP]
    by_cases hne : free = []
    · subst hne
      have hc : ∀ bits, next x first [] M bits = (some !lost x M, first, [], M) := fun _ => rfl
      simp only [hc, foldl_step_some, Option.getD_some]
      have hfull : ∀ v, board x [] M v ≠ none := fun v h => by
        simpa using board_eq_none_iff.1 h
      rw [alternation_const, avoiderWins_iff_of_full hfull, ← lost_iff]
      cases lost x M <;> simp
    have hfree : ∃ v, board x free M v = none := by
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil free hne
      exact ⟨⟨y, hf y hy⟩, board_eq_none_iff.2 hy⟩
    have hlegal (bits : List Bool) (hl : legal x free (choice bits) = true) :
        Alternation true (List.replicate (2 * B * r) 1) (fun rest =>
            ((blocks B r rest).foldl (step x B) (next x first free M bits)).1.getD false = true) ↔
          AvoiderWins x.avoiderSets (role !first)
            (board x (free.filter (· != cell x (choice bits)))
              (if first then addCell x M (cell x (choice bits)) else M)) := by
      simp only [next, List.isEmpty_iff, hne, ↓reduceIte, hl]
      set v := cell x (choice bits)
      obtain ⟨hi, hvf⟩ := legal_eq_true_iff.1 hl
      have hv : v = x.cells[choice bits] := List.getD_eq_getElem _ _ hi
      refine alternation_foldl_step r _ _ _ (fun y hy => hf y (List.mem_of_mem_filter hy))
        (fun y hy => ?_) ?_
      · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hy
        split_ifs
        · simp [addCell, hd y hy.1, hy.2]
        · exact hd y hy.1
      · have he : (free.filter (· != v)).toFinset = free.toFinset.erase v := by
          ext
          simp [and_comm]
        rw [he]
        have := Finset.card_erase_lt_of_mem (List.mem_toFinset.2 (hv ▸ hvf))
        omega
    have hillegal (bits : List Bool) (hl : ¬legal x free (choice bits) = true) :
        Alternation true (List.replicate (2 * B * r) 1) (fun rest =>
            ((blocks B r rest).foldl (step x B) (next x first free M bits)).1.getD false = true) ↔
          (!first) = true := by
      simp only [next, List.isEmpty_iff, hne, ↓reduceIte, hl, Bool.false_eq_true,
        foldl_step_some, Option.getD_some]
      exact alternation_const
    cases first
    · rw [alternation_moverBits_false (F := fun bits rest => ((blocks B r rest).foldl (step x B)
        (next x false free M bits)).1.getD false = true)]
      have hy (y : List Bool) : Alternation true (List.replicate (2 * B * r) 1) (fun rest =>
          ((blocks B r rest).foldl (step x B) (next x false free M y)).1.getD false = true) ↔
            (legal x free (choice y) = true →
              AvoiderWins x.avoiderSets .avoider
                (board x (free.filter (· != cell x (choice y))) M)) := by
        by_cases hl : legal x free (choice y) = true
        · rw [hlegal y hl]
          simp [hl, role]
        · rw [hillegal y hl]
          simp [hl]
      simp only [hy]
      rw [forall_legal_iff (R := fun v => AvoiderWins x.avoiderSets .avoider
        (board x (free.filter (· != v)) M))]
      simp only [role, Bool.false_eq_true, ↓reduceIte]
      rw [avoiderWins_enforcer_iff hfree]
      constructor
      · intro h w hw
        have hw' := board_eq_none_iff.1 hw
        rw [← board_claim_enforcer w.property (hd _ hw')]
        exact h w.val w.property hw'
      · intro h v hv hvf
        rw [board_claim_enforcer hv (hd v hvf)]
        exact h ⟨v, hv⟩ (board_eq_none_iff.2 hvf)
    · rw [alternation_moverBits_true (F := fun bits rest => ((blocks B r rest).foldl (step x B)
        (next x true free M bits)).1.getD false = true)]
      have hx (y : List Bool) : Alternation true (List.replicate (2 * B * r) 1) (fun rest =>
          ((blocks B r rest).foldl (step x B) (next x true free M y)).1.getD false = true) ↔
            (legal x free (choice y) = true ∧
              AvoiderWins x.avoiderSets .enforcer (board x (free.filter (· != cell x (choice y)))
                (addCell x M (cell x (choice y))))) := by
        by_cases hl : legal x free (choice y) = true
        · rw [hlegal y hl]
          simp [hl, role]
        · rw [hillegal y hl]
          simp [hl]
      simp only [hx]
      rw [exists_legal_iff (R := fun v => AvoiderWins x.avoiderSets .enforcer
        (board x (free.filter (· != v)) (addCell x M v)))]
      simp only [role, ↓reduceIte]
      rw [avoiderWins_avoider_iff hfree]
      constructor
      · rintro ⟨v, hv, hvf, h⟩
        rw [board_claim_avoider hv] at h
        exact ⟨⟨v, hv⟩, board_eq_none_iff.2 hvf, h⟩
      · rintro ⟨w, hw, h⟩
        exact ⟨w.val, w.property, board_eq_none_iff.1 hw,
          by rwa [board_claim_avoider w.property]⟩

/-! ### The game verifier -/

variable (x) in
/-- The number of blocks: more than the number of moves of any play. -/
def rounds : ℕ := x.cells.length + 1

variable (x) in
/-- The outcome of the play replayed from the moves `z`. -/
def outcome (z : List Bool) : Bool :=
  ((blocks x.cells.length (rounds x) z).foldl (step x x.cells.length)
    (none, x.avoiderFirst, x.cells, [])).1.getD false

/-- **The winning condition of the avoider-enforcer game as a game of single-bit moves.** -/
def verifier (q : AvoiderEnforcerInstance × List Bool) : Bool := outcome q.1 q.2

private theorem length_cells_le (x : AvoiderEnforcerInstance) :
    x.cells.length ≤ (encAvoiderEnforcer x).length := by
  have h₂ := length_le_length_encList encNat x.cells
  rw [encAvoiderEnforcer_apply]
  enc_len

/-- **The replay is a game verifier of the avoider-enforcer problem**, with `2 * (n + 1) ^ 2`
single-bit moves on instances of encoded length `n`. -/
theorem isGameVerifier_verifier :
    IsGameVerifier encAvoiderEnforcer ((Polynomial.X + 1) ^ 2) verifier AvoiderEnforcer := by
  intro x
  set N := (encAvoiderEnforcer x).length
  set n := x.cells.length
  have hn : n ≤ N := length_cells_le x
  have hle : 2 * n * rounds x ≤ 2 * ((Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval N := by
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      rounds]
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left 2 ?_
    calc n * (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
      _ ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [← Nat.add_sub_cancel' hle, List.replicate_add,
    alternation_append_iff fun z => by
      rw [sum_replicate_one, verifier, verifier, outcome, outcome, blocks_take]]
  simp only [mem_AvoiderEnforcer, verifier, outcome]
  have hb : board x x.cells [] = fun _ => none := by
    funext v
    simp [board, v.property]
  rw [alternation_foldl_step (rounds x) x.avoiderFirst x.cells [] (fun _ h => h) (by simp)
    (Nat.lt_succ_of_le x.cells.toFinset_card_le), hb]
  rfl

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime

/-- Plays encoded as framed tuples `(outcome, (first, (free, avoider)))`. -/
abbrev encPlay : Play ↪ List Bool :=
  encProd (encSilentOption encBool) (encProd encBool (encProd (encList encNat) (encList encNat)))

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_choice {z : γ → List Bool}
    (hz : ComputableInPolyTime z encIn (encList encBool)) :
    ComputableInPolyTime (fun a => choice (z a)) encIn encUnary :=
  idxOfWithInput hz (const true)

private theorem computableInPolyTime_cell {X : γ → AvoiderEnforcerInstance} {i : γ → ℕ}
    (hX : ComputableInPolyTime X encIn encAvoiderEnforcer)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => cell (X a) (i a)) encIn encNat := by
  unfold cell
  exact (listGetD 0).comp ((encAvoiderEnforcer_cells_polyTime hX).prod hi)

attribute [local fun_prop] computableInPolyTime_choice computableInPolyTime_cell

private theorem computableInPolyTime_lost {X : γ → AvoiderEnforcerInstance} {M : γ → List ℕ}
    (hX : ComputableInPolyTime X encIn encAvoiderEnforcer)
    (hM : ComputableInPolyTime M encIn (encList encNat)) :
    ComputableInPolyTime (fun a => lost (X a) (M a)) encIn encBool := by
  unfold lost
  simp only [List.decide_mem_eq_any]
  fun_prop

private theorem computableInPolyTime_legal {X : γ → AvoiderEnforcerInstance}
    {free : γ → List ℕ} {i : γ → ℕ} (hX : ComputableInPolyTime X encIn encAvoiderEnforcer)
    (hfree : ComputableInPolyTime free encIn (encList encNat))
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun a => legal (X a) (free a) (i a)) encIn encBool := by
  unfold legal
  simp only [List.decide_mem_eq_any]
  fun_prop

private theorem computableInPolyTime_addCell {X : γ → AvoiderEnforcerInstance}
    {M : γ → List ℕ} {v : γ → ℕ} (hX : ComputableInPolyTime X encIn encAvoiderEnforcer)
    (hM : ComputableInPolyTime M encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => addCell (X a) (M a) (v a)) encIn (encList encNat) := by
  unfold addCell
  simp only [List.decide_mem_eq_any]
  fun_prop

attribute [local fun_prop] computableInPolyTime_lost computableInPolyTime_legal
  computableInPolyTime_addCell

/-- A move is polynomial-time. -/
private theorem computableInPolyTime_next {X : γ → AvoiderEnforcerInstance} {first : γ → Bool}
    {free M : γ → List ℕ} {bits : γ → List Bool}
    (hX : ComputableInPolyTime X encIn encAvoiderEnforcer)
    (hfirst : ComputableInPolyTime first encIn encBool)
    (hfree : ComputableInPolyTime free encIn (encList encNat))
    (hM : ComputableInPolyTime M encIn (encList encNat))
    (hbits : ComputableInPolyTime bits encIn (encList encBool)) :
    ComputableInPolyTime (fun a => next (X a) (first a) (free a) (M a) (bits a)) encIn
      encPlay := by
  unfold next
  have hM' : ComputableInPolyTime (fun a => if first a then
      addCell (X a) (M a) (cell (X a) (choice (bits a))) else M a) encIn (encList encNat) :=
    ite' hfirst (by fun_prop) hM
  exact ite' (by fun_prop) (by fun_prop) (ite' (by fun_prop) (by fun_prop) (by fun_prop))

/-- **A block adds at most the size of the cell list to a play.** -/
theorem length_encPlay_step_le (x : AvoiderEnforcerInstance) (B : ℕ) (st : Play)
    (block : List Bool) :
    (encPlay (step x B st block)).length ≤
      (encPlay st).length + (encList encNat x.cells).length + 4 := by
  obtain ⟨o, first, free, M⟩ := st
  simp only [step]
  split_ifs with ho
  · omega
  · have ho' : o = none := by cases o <;> simp_all
    subst ho'
    unfold next
    have h1 := ComputableInDegree.length_encList_filter_le encNat
      (· != cell x (choice (moverBits B first block))) free
    have h2 := ComputableInDegree.length_encList_filter_le encNat
      (fun c => decide (c ∈ M) || c == cell x (choice (moverBits B first block))) x.cells
    split_ifs with he hl hf
    · enc_len
    · enc_len [addCell] at h1 h2 ⊢
    · enc_len at h1 ⊢
    · enc_len

/-- The inputs of the verifier: an instance and the moves. -/
private abbrev encInput : AvoiderEnforcerInstance × List Bool ↪ List Bool :=
  encProd encAvoiderEnforcer encBits

/-- The inputs of a block of the replay: the input of the verifier, a play and a block. -/
private abbrev encStep : ((AvoiderEnforcerInstance × List Bool) × Play) × List Bool ↪ List Bool :=
  encProd (encProd encInput encPlay) encBits

/-- **The replay is polynomial-time**: a fold over the blocks whose state grows by at most the size
of the cell list per block. -/
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encProd encAvoiderEnforcer encBits) encBool := by
  have hblocks : ComputableInPolyTime
      (fun x : AvoiderEnforcerInstance × List Bool =>
        blocks x.1.cells.length (rounds x.1) x.2) encInput (encList encBits) := by
    polytime [blocks, rounds]
  have hstep : ComputableInPolyTime
      (fun p : ((AvoiderEnforcerInstance × List Bool) × Play) × List Bool =>
        step p.1.1.1 p.1.1.1.cells.length p.1.2 p.2) encStep encPlay := by
    have _ : ComputableInPolyTime
        (fun p : ((AvoiderEnforcerInstance × List Bool) × Play) × List Bool =>
          next p.1.1.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
            (moverBits p.1.1.1.cells.length p.1.2.2.1 p.2)) encStep encPlay :=
      computableInPolyTime_next (by polytime) (by polytime) (by polytime) (by polytime)
        (by polytime)
    polytime [step]
  have _ := foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (step := fun x : AvoiderEnforcerInstance × List Bool => step x.1 x.1.cells.length)
    (by polytime : ComputableInPolyTime
      (fun x : AvoiderEnforcerInstance × List Bool =>
        ((none, x.1.avoiderFirst, x.1.cells, []) : Play)) encInput encPlay)
    ⟨hblocks, hstep, inferInstance, inferInstance⟩
    (growth := fun x => (encInput x).length + 4)
    ⟨by growth_poly, fun x st b _ => (length_encPlay_step_le _ _ st b).trans (by
      enc_len [encInput, encAvoiderEnforcer_apply])⟩
  polytime [verifier, outcome, rounds]

end PolyTime

end AvoiderEnforcer

open AvoiderEnforcer

/-- **The avoider-enforcer problem is in `PSPACE`**: it is a game of polynomially many moves whose
winning condition is polynomial-time. -/
theorem AvoiderEnforcer_mem_PSPACE : AvoiderEnforcer ∈ PSPACE encAvoiderEnforcer :=
  isGameVerifier_verifier.mem_PSPACE computableInPolyTime_verifier

end Cslib.Complexity
