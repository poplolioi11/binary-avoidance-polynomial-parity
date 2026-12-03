import FirstOccurrence
import WeightedWords

namespace ThreeForbiddenCubic

open ParityWord

def pattern010 : Word := [false, true, false]
def patternLongZeroRun : Word := [false, false, false, false, false, false, false, false, false, true]
def patternPairedOnes : Word := [false, false, false, true, true, false, true, true, false, false]

private def Contains (pattern word : Word) : Prop :=
  ∃ before after : Word, word = before ++ pattern ++ after

private def StartsWith (pattern word : Word) : Prop :=
  ∃ after : Word, word = pattern ++ after

private theorem avoids_iff (pattern word : Word) : Avoids pattern word ↔ ¬ Contains pattern word := by
  constructor
  · intro avoids
    rintro ⟨before, after, eq⟩
    exact avoids before.length ⟨before, after, rfl, eq⟩
  · intro absent i occurrence
    obtain ⟨before, after, _, eq⟩ := occurrence
    exact absent ⟨before, after, eq⟩

private theorem contains_reverse_forward {pattern word : Word} (hit : Contains pattern word) :
    Contains pattern.reverse word.reverse := by
  obtain ⟨before, after, eq⟩ := hit
  refine ⟨after.reverse, before.reverse, ?_⟩
  rw [eq]
  simp [List.reverse_append, List.append_assoc]

private theorem contains_reverse (pattern word : Word) :
    Contains pattern.reverse word.reverse ↔ Contains pattern word := by
  constructor
  · intro occurrence
    simpa only [List.reverse_reverse] using contains_reverse_forward occurrence
  · exact contains_reverse_forward

private theorem contains_cons (pattern word : Word) (bit : Bool) :
    Contains pattern (bit :: word) ↔ StartsWith pattern (bit :: word) ∨ Contains pattern word := by
  constructor
  · rintro ⟨before, after, eq⟩
    cases before with
    | nil => exact Or.inl ⟨after, by simpa using eq⟩
    | cons head before =>
      change bit :: word = head :: (before ++ pattern ++ after) at eq
      exact Or.inr ⟨before, after, (List.cons.inj eq).2⟩
  · rintro (⟨after, eq⟩ | ⟨before, after, eq⟩)
    · exact ⟨[], after, by simpa using eq⟩
    · exact ⟨bit :: before, after, congrArg (List.cons bit) eq⟩

private theorem take_append_length (before after : Word) :
    (before ++ after).take before.length = before := by
  induction before with
  | nil => rfl
  | cons head before ih => simp [List.take, ih]

private theorem take_nested (word : Word) {small large : Nat} (ordered : small ≤ large) :
    (word.take large).take small = word.take small := by
  induction small generalizing large word with
  | zero => cases large <;> rfl
  | succ small ih =>
    cases large with
    | zero => omega
    | succ large =>
      cases word with
      | nil => rfl
      | cons bit word =>
        simp only [List.take]
        rw [ih word (by omega : small ≤ large)]

private theorem take_length_le (word : Word) (n : Nat) : (word.take n).length ≤ n := by
  induction n generalizing word with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    cases word with
    | nil => simp [List.take]
    | cons bit word =>
      simp only [List.take, List.length]
      exact Nat.succ_le_succ (ih word)

private def starts (pattern word : Word) : Bool := decide (word.take pattern.length = pattern)

private theorem starts_iff (pattern word : Word) :
    starts pattern word = true ↔ StartsWith pattern word := by
  constructor
  · intro works
    have takeEq : word.take pattern.length = pattern := of_decide_eq_true works
    refine ⟨word.drop pattern.length, ?_⟩
    calc
      word = word.take pattern.length ++ word.drop pattern.length :=
        (List.take_append_drop _ _).symm
      _ = pattern ++ word.drop pattern.length :=
        congrArg (fun first => first ++ word.drop pattern.length) takeEq
  · rintro ⟨after, rfl⟩
    exact decide_eq_true (take_append_length pattern after)

private def badPrefix (word : Word) : Bool :=
  starts pattern010.reverse word || starts patternLongZeroRun.reverse word || starts patternPairedOnes.reverse word

private theorem badPrefix_iff (word : Word) : badPrefix word = true ↔
    StartsWith pattern010.reverse word ∨ StartsWith patternLongZeroRun.reverse word ∨ StartsWith patternPairedOnes.reverse word := by
  simp [badPrefix, starts_iff, or_assoc]

private theorem badPrefix_take (word : Word) : badPrefix (word.take 10) = badPrefix word := by
  have matched0 : (word.take 10).take pattern010.reverse.length = word.take pattern010.reverse.length :=
    take_nested word (show pattern010.reverse.length ≤ 10 by decide)
  have matched1 : (word.take 10).take patternLongZeroRun.reverse.length = word.take patternLongZeroRun.reverse.length :=
    take_nested word (show patternLongZeroRun.reverse.length ≤ 10 by decide)
  have matched2 : (word.take 10).take patternPairedOnes.reverse.length = word.take patternPairedOnes.reverse.length :=
    take_nested word (show patternPairedOnes.reverse.length ≤ 10 by decide)
  simp only [badPrefix, starts, matched0, matched1, matched2]

inductive SuffixState where
  | empty
  | suffix0
  | suffix00
  | suffix01
  | suffix000
  | suffix0000
  | suffix0001
  | suffix00000
  | suffix00011
  | suffix000000
  | suffix000110
  | suffix0000000
  | suffix0001101
  | suffix00000000
  | suffix00011011
  | suffix000000000
  | suffix000110110
  deriving DecidableEq

open SuffixState

private def stateFromShortPrefix (word : Word) : SuffixState :=
  if starts [false, true, true, false, true, true, false, false, false] word then suffix000110110
  else if starts [false, false, false, false, false, false, false, false, false] word then suffix000000000
  else if starts [true, true, false, true, true, false, false, false] word then suffix00011011
  else if starts [false, false, false, false, false, false, false, false] word then suffix00000000
  else if starts [true, false, true, true, false, false, false] word then suffix0001101
  else if starts [false, false, false, false, false, false, false] word then suffix0000000
  else if starts [false, true, true, false, false, false] word then suffix000110
  else if starts [false, false, false, false, false, false] word then suffix000000
  else if starts [true, true, false, false, false] word then suffix00011
  else if starts [false, false, false, false, false] word then suffix00000
  else if starts [true, false, false, false] word then suffix0001
  else if starts [false, false, false, false] word then suffix0000
  else if starts [false, false, false] word then suffix000
  else if starts [true, false] word then suffix01
  else if starts [false, false] word then suffix00
  else if starts [false] word then suffix0
  else empty

def stateOf (word : Word) : SuffixState := stateFromShortPrefix (word.take 9)

def transition : SuffixState → Bool → Option SuffixState
  | empty, false => some suffix0
  | empty, true => some empty
  | suffix0, false => some suffix00
  | suffix0, true => some suffix01
  | suffix00, false => some suffix000
  | suffix00, true => some suffix01
  | suffix01, false => none
  | suffix01, true => some empty
  | suffix000, false => some suffix0000
  | suffix000, true => some suffix0001
  | suffix0000, false => some suffix00000
  | suffix0000, true => some suffix0001
  | suffix0001, false => none
  | suffix0001, true => some suffix00011
  | suffix00000, false => some suffix000000
  | suffix00000, true => some suffix0001
  | suffix00011, false => some suffix000110
  | suffix00011, true => some empty
  | suffix000000, false => some suffix0000000
  | suffix000000, true => some suffix0001
  | suffix000110, false => some suffix00
  | suffix000110, true => some suffix0001101
  | suffix0000000, false => some suffix00000000
  | suffix0000000, true => some suffix0001
  | suffix0001101, false => none
  | suffix0001101, true => some suffix00011011
  | suffix00000000, false => some suffix000000000
  | suffix00000000, true => some suffix0001
  | suffix00011011, false => some suffix000110110
  | suffix00011011, true => some empty
  | suffix000000000, false => some suffix000000000
  | suffix000000000, true => none
  | suffix000110110, false => none
  | suffix000110110, true => some suffix01

private def actualStep (word : Word) (bit : Bool) : Option SuffixState :=
  if badPrefix (bit :: word) then none else some (stateOf (bit :: word))

private def shortWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => [] :: ((shortWords n).map (List.cons false) ++ (shortWords n).map (List.cons true))

private theorem mem_shortWords (word : Word) (n : Nat) (bound : word.length ≤ n) :
    word ∈ shortWords n := by
  induction n generalizing word with
  | zero =>
    cases word with
    | nil => simp [shortWords]
    | cons bit word => simp at bound
  | succ n ih =>
    cases word with
    | nil => simp [shortWords]
    | cons bit word =>
      have tailMem : word ∈ shortWords n := ih word (by simp at bound; omega)
      apply List.mem_cons.mpr
      right
      apply (mem_append_iff _ _ _).mpr
      cases bit with
      | false => exact Or.inl (List.mem_map.mpr ⟨word, tailMem, rfl⟩)
      | true => exact Or.inr (List.mem_map.mpr ⟨word, tailMem, rfl⟩)

private def finiteCheck (word : Word) : Bool := decide
  (transition (stateOf word) false = actualStep word false ∧
    transition (stateOf word) true = actualStep word true)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem checkedShortWords : (shortWords 9).all finiteCheck = true := by decide

private theorem actualStep_take (word : Word) (bit : Bool) :
    actualStep (word.take 9) bit = actualStep word bit := by
  have samePrefix : badPrefix (bit :: word.take 9) = badPrefix (bit :: word) :=
    badPrefix_take (bit :: word)
  have sameState : stateOf (bit :: word.take 9) = stateOf (bit :: word) := by
    simp only [stateOf, List.take]
    rw [take_nested word (by decide : 8 ≤ 9)]
  simp only [actualStep, samePrefix, sameState]

private theorem transition_matches (word : Word) (bit : Bool) :
    transition (stateOf word) bit = actualStep word bit := by
  have stateEq : stateOf (word.take 9) = stateOf word := by
    simp only [stateOf, take_nested word (by decide : 9 ≤ 9)]
  have checked := List.all_eq_true.mp checkedShortWords (word.take 9)
    (mem_shortWords (word.take 9) 9 (take_length_le word 9))
  have both : transition (stateOf (word.take 9)) false = actualStep (word.take 9) false ∧
      transition (stateOf (word.take 9)) true = actualStep (word.take 9) true :=
    of_decide_eq_true checked
  rw [← stateEq, ← actualStep_take word bit]
  cases bit with
  | false => exact both.1
  | true => exact both.2

def ValidFront (word : Word) : Prop :=
    ¬ Contains pattern010.reverse word ∧ ¬ Contains patternLongZeroRun.reverse word ∧ ¬ Contains patternPairedOnes.reverse word

@[simp] theorem validFront_empty : ValidFront [] := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨_, _, same⟩ <;>
    have length := congrArg List.length same <;>
    simp [pattern010, patternLongZeroRun, patternPairedOnes] at length <;> omega

theorem validFront_reverse (word : Word) :
    ValidFront word.reverse ↔ Avoids pattern010 word ∧ Avoids patternLongZeroRun word ∧ Avoids patternPairedOnes word := by
  simp only [ValidFront, contains_reverse, avoids_iff]

private theorem validFront_cons (bit : Bool) (word : Word) :
    ValidFront (bit :: word) ↔ ValidFront word ∧ badPrefix (bit :: word) = false := by
  have prefixRule := badPrefix_iff (bit :: word)
  unfold ValidFront
  simp only [contains_cons, not_or]
  constructor
  · rintro ⟨⟨noStart0, noWord0⟩, ⟨noStart1, noWord1⟩, ⟨noStart2, noWord2⟩⟩
    refine ⟨⟨noWord0, noWord1, noWord2⟩, ?_⟩
    cases found : badPrefix (bit :: word) with
    | false => rfl
    | true =>
      rcases prefixRule.mp found with h | h | h
      · exact (noStart0 h).elim
      · exact (noStart1 h).elim
      · exact (noStart2 h).elim
  · rintro ⟨⟨noWord0, noWord1, noWord2⟩, flag⟩
    have reject (startsOne : StartsWith pattern010.reverse (bit :: word) ∨
        StartsWith patternLongZeroRun.reverse (bit :: word) ∨
        StartsWith patternPairedOnes.reverse (bit :: word)) : False := by
      have found := prefixRule.mpr startsOne
      simp [flag] at found
    exact ⟨⟨fun start => reject (Or.inl start), noWord0⟩,
           ⟨fun start => reject (Or.inr (Or.inl start)), noWord1⟩,
           ⟨fun start => reject (Or.inr (Or.inr start)), noWord2⟩⟩

def runFront : Word → Option SuffixState
  | [] => some empty
  | bit :: word => (runFront word).bind (fun learned => transition learned bit)

noncomputable local instance decideFront (p : Prop) : Decidable p := Classical.propDecidable p

theorem runFront_semantics (word : Word) :
    runFront word = if ValidFront word then some (stateOf word) else none := by
  induction word with
  | nil => simp [runFront, stateOf, stateFromShortPrefix, starts]
  | cons bit word ih =>
    by_cases good : ValidFront word
    · rw [runFront, ih, if_pos good]
      change transition (stateOf word) bit = _
      rw [transition_matches, validFront_cons]
      cases rejected : badPrefix (bit :: word) <;> simp [actualStep, good, rejected]
    · simp [runFront, ih, good, validFront_cons]

end ThreeForbiddenCubic
