import FirstOccurrence
import WeightedWords

namespace TwoForbiddenQuadratic

open ParityWord

def pattern010 : Word := [false, true, false]
def pattern000001100 : Word := [false, false, false, false, false, true, true, false, false]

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
  starts pattern010.reverse word || starts pattern000001100.reverse word

private theorem badPrefix_iff (word : Word) :
    badPrefix word = true ↔
      StartsWith pattern010.reverse word ∨ StartsWith pattern000001100.reverse word := by
  simp [badPrefix, starts_iff]

private theorem badPrefix_take (word : Word) : badPrefix (word.take 9) = badPrefix word := by
  have short : (word.take 9).take pattern010.reverse.length = word.take pattern010.reverse.length :=
    take_nested word (show pattern010.reverse.length ≤ 9 by decide)
  have long : (word.take 9).take pattern000001100.reverse.length =
      word.take pattern000001100.reverse.length :=
    take_nested word (show pattern000001100.reverse.length ≤ 9 by decide)
  simp only [badPrefix, starts, short, long]

inductive SuffixState where
  | empty | zero | zeroZero | zeroOne | zerosThree | zerosFour | zerosFive
  | zerosFiveOne | zerosFiveOnesTwo | zerosFiveOnesTwoZero
  deriving DecidableEq

open SuffixState

private def stateFromShortPrefix (word : Word) : SuffixState :=
  if starts [false, true, true, false, false, false, false, false] word then zerosFiveOnesTwoZero
  else if starts [true, true, false, false, false, false, false] word then zerosFiveOnesTwo
  else if starts [true, false, false, false, false, false] word then zerosFiveOne
  else if starts [false, false, false, false, false] word then zerosFive
  else if starts [false, false, false, false] word then zerosFour
  else if starts [false, false, false] word then zerosThree
  else if starts [true, false] word then zeroOne
  else if starts [false, false] word then zeroZero
  else if starts [false] word then zero
  else empty

def stateOf (word : Word) : SuffixState := stateFromShortPrefix (word.take 8)

def transition : SuffixState → Bool → Option SuffixState
  | empty, false => some zero
  | empty, true => some empty
  | zero, false => some zeroZero
  | zero, true => some zeroOne
  | zeroZero, false => some zerosThree
  | zeroZero, true => some zeroOne
  | zeroOne, false => none
  | zeroOne, true => some empty
  | zerosThree, false => some zerosFour
  | zerosThree, true => some zeroOne
  | zerosFour, false => some zerosFive
  | zerosFour, true => some zeroOne
  | zerosFive, false => some zerosFive
  | zerosFive, true => some zerosFiveOne
  | zerosFiveOne, false => none
  | zerosFiveOne, true => some zerosFiveOnesTwo
  | zerosFiveOnesTwo, false => some zerosFiveOnesTwoZero
  | zerosFiveOnesTwo, true => some empty
  | zerosFiveOnesTwoZero, false => none
  | zerosFiveOnesTwoZero, true => some zeroOne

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

set_option maxRecDepth 20000 in
private theorem checkedShortWords : (shortWords 8).all finiteCheck = true := by decide

private theorem actualStep_take (word : Word) (bit : Bool) :
    actualStep (word.take 8) bit = actualStep word bit := by
  have samePrefix : badPrefix (bit :: word.take 8) = badPrefix (bit :: word) :=
    badPrefix_take (bit :: word)
  have sameState : stateOf (bit :: word.take 8) = stateOf (bit :: word) := by
    simp only [stateOf, List.take]
    rw [take_nested word (by decide : 7 ≤ 8)]
  simp only [actualStep, samePrefix, sameState]

private theorem transition_matches (word : Word) (bit : Bool) :
    transition (stateOf word) bit = actualStep word bit := by
  have stateEq : stateOf (word.take 8) = stateOf word := by
    simp only [stateOf, take_nested word (by decide : 8 ≤ 8)]
  have checked := List.all_eq_true.mp checkedShortWords (word.take 8)
    (mem_shortWords (word.take 8) 8 (take_length_le word 8))
  have both : transition (stateOf (word.take 8)) false = actualStep (word.take 8) false ∧
      transition (stateOf (word.take 8)) true = actualStep (word.take 8) true :=
    of_decide_eq_true checked
  rw [← stateEq, ← actualStep_take word bit]
  cases bit with
  | false => exact both.1
  | true => exact both.2

def ValidFront (word : Word) : Prop :=
  ¬ Contains pattern010.reverse word ∧ ¬ Contains pattern000001100.reverse word

@[simp] theorem validFront_empty : ValidFront [] := by
  constructor <;> rintro ⟨_, _, same⟩ <;>
    have length := congrArg List.length same <;>
    simp [pattern010, pattern000001100] at length <;> omega

theorem validFront_reverse (word : Word) :
    ValidFront word.reverse ↔ Avoids pattern010 word ∧ Avoids pattern000001100 word := by
  unfold ValidFront
  rw [contains_reverse, contains_reverse, avoids_iff, avoids_iff]

private theorem validFront_cons (bit : Bool) (word : Word) :
    ValidFront (bit :: word) ↔ ValidFront word ∧ badPrefix (bit :: word) = false := by
  have prefixRule := badPrefix_iff (bit :: word)
  unfold ValidFront
  rw [contains_cons, contains_cons]
  constructor
  · rintro ⟨noShort, noLong⟩
    refine ⟨⟨fun occurrence => noShort (Or.inr occurrence),
      fun occurrence => noLong (Or.inr occurrence)⟩, ?_⟩
    cases found : badPrefix (bit :: word) with
    | false => rfl
    | true =>
      rcases prefixRule.mp found with short | long
      · exact (noShort (Or.inl short)).elim
      · exact (noLong (Or.inl long)).elim
  · rintro ⟨⟨noShort, noLong⟩, flag⟩
    have noPrefix (start : StartsWith pattern010.reverse (bit :: word) ∨
        StartsWith pattern000001100.reverse (bit :: word)) : False := by
      have rejects := prefixRule.mpr start
      simp [flag] at rejects
    exact ⟨fun occurrence => occurrence.elim (fun start => noPrefix (Or.inl start)) noShort,
      fun occurrence => occurrence.elim (fun start => noPrefix (Or.inr start)) noLong⟩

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

end TwoForbiddenQuadratic
