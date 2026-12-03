import CubicLanguage
import CubicRecurrence

namespace ThreeForbiddenCubic

open ParityWord

private def noCounts : Vec := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def addCounts (u v : Vec) : Vec :=
  ⟨u.empty + v.empty,
   u.suffix0 + v.suffix0,
   u.suffix00 + v.suffix00,
   u.suffix01 + v.suffix01,
   u.suffix000 + v.suffix000,
   u.suffix0000 + v.suffix0000,
   u.suffix0001 + v.suffix0001,
   u.suffix00000 + v.suffix00000,
   u.suffix00011 + v.suffix00011,
   u.suffix000000 + v.suffix000000,
   u.suffix000110 + v.suffix000110,
   u.suffix0000000 + v.suffix0000000,
   u.suffix0001101 + v.suffix0001101,
   u.suffix00000000 + v.suffix00000000,
   u.suffix00011011 + v.suffix00011011,
   u.suffix000000000 + v.suffix000000000,
   u.suffix000110110 + v.suffix000110110⟩

private theorem addCounts_exchange (a b c d : Vec) :
    addCounts (addCounts a b) (addCounts c d) = addCounts (addCounts a c) (addCounts b d) := by
  simp [addCounts, Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem step_addCounts (u v : Vec) :
    step (addCounts u v) = addCounts (step u) (step v) := by
  simp [step, addCounts, Int.neg_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem dot_total_addCounts (u v : Vec) :
    dot totalRow (addCounts u v) = dot totalRow u + dot totalRow v := by
  simp only [dot, totalRow, addCounts, Int.one_mul]
  omega

private def oneState (state : SuffixState) (value : Int) : Vec :=
  match state with
  | .empty => ⟨value, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix0 => ⟨0, value, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix00 => ⟨0, 0, value, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix01 => ⟨0, 0, 0, value, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix000 => ⟨0, 0, 0, 0, value, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix0000 => ⟨0, 0, 0, 0, 0, value, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix0001 => ⟨0, 0, 0, 0, 0, 0, value, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix00000 => ⟨0, 0, 0, 0, 0, 0, 0, value, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix00011 => ⟨0, 0, 0, 0, 0, 0, 0, 0, value, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix000000 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, value, 0, 0, 0, 0, 0, 0, 0⟩
  | .suffix000110 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, value, 0, 0, 0, 0, 0, 0⟩
  | .suffix0000000 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, value, 0, 0, 0, 0, 0⟩
  | .suffix0001101 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, value, 0, 0, 0, 0⟩
  | .suffix00000000 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, value, 0, 0, 0⟩
  | .suffix00011011 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, value, 0, 0⟩
  | .suffix000000000 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, value, 0⟩
  | .suffix000110110 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, value⟩

private def contribution (word : Word) : Vec :=
  match runFront word with
  | some state => oneState state (signWord word)
  | none => noCounts

private theorem contribution_step (word : Word) :
    addCounts (contribution (false :: word)) (contribution (true :: word)) =
      step (contribution word) := by
  cases accepted : runFront word with
  | none => simp [contribution, runFront, accepted, noCounts, addCounts, step]
  | some state =>
    cases state <;> simp [contribution, runFront, accepted, transition, signWord,
      oneState, noCounts, addCounts, step]

private def aggregate : List Word → Vec
  | [] => noCounts
  | word :: words => addCounts (contribution word) (aggregate words)

private theorem aggregate_append (xs ys : List Word) :
    aggregate (xs ++ ys) = addCounts (aggregate xs) (aggregate ys) := by
  induction xs with
  | nil => simp only [List.nil_append, aggregate, addCounts, noCounts, Int.zero_add]
  | cons x xs ih =>
    change addCounts (contribution x) (aggregate (xs ++ ys)) =
      addCounts (addCounts (contribution x) (aggregate xs)) (aggregate ys)
    rw [ih]
    simp [addCounts, Int.add_assoc]

private theorem aggregate_step (words : List Word) :
    addCounts (aggregate (words.map (List.cons false))) (aggregate (words.map (List.cons true))) =
      step (aggregate words) := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp only [List.map, aggregate]
    rw [addCounts_exchange, contribution_step, ih, step_addCounts]

private def frontWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (frontWords n).map (List.cons false) ++ (frontWords n).map (List.cons true)

private theorem frontWords_eq_reverse (n : Nat) :
    frontWords n = (binaryWords n).map List.reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [frontWords, binaryWords, List.map_map, Function.comp_def, List.reverse_append, ih]

private theorem aggregate_frontWords (n : Nat) : aggregate (frontWords n) = stateAt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change aggregate ((frontWords n).map (List.cons false) ++
      (frontWords n).map (List.cons true)) = step (stateAt n)
    rw [aggregate_append, aggregate_step, ih]

noncomputable local instance decideCubic (p : Prop) : Decidable p := Classical.propDecidable p

private theorem total_contribution (word : Word) :
    dot totalRow (contribution word) = if ValidFront word then signWord word else 0 := by
  by_cases good : ValidFront word
  · have accepted : runFront word = some (stateOf word) := by
      rw [runFront_semantics, if_pos good]
    cases known : stateOf word <;>
      simp [contribution, accepted, known, oneState, dot, totalRow, good]
  · have rejected : runFront word = none := by rw [runFront_semantics, if_neg good]
    simp [contribution, rejected, dot, totalRow, noCounts, good]

private theorem total_aggregate (words : List Word) :
    dot totalRow (aggregate words) = intSum (fun x => if ValidFront x then signWord x else 0) words := by
  induction words with
  | nil => rfl
  | cons word words ih => simp [aggregate, dot_total_addCounts, ih, total_contribution, intSum]

private theorem signWord_reverse (word : Word) : signWord word.reverse = signWord word := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    cases bit <;> simp [List.reverse_cons, signWord_append, signWord, ih, Int.mul_neg]

private def avoidsAll (word : Word) : Prop :=
  Avoids pattern010 word ∧ Avoids patternLongZeroRun word ∧ Avoids patternPairedOnes word

/-- The signed sum over all words of length `n` that avoid the three displayed patterns. -/
noncomputable def avoidanceImbalance (n : Nat) : Int :=
  intSum (fun word => if avoidsAll word then signWord word else 0) (binaryWords n)

theorem avoidanceImbalance_eq_total (n : Nat) :
    avoidanceImbalance n = dot totalRow (stateAt n) := by
  rw [← aggregate_frontWords, total_aggregate, frontWords_eq_reverse, intSum_map]
  unfold avoidanceImbalance
  refine intSum_congr _ _ _ (fun word _ => ?_)
  simp only [avoidsAll, validFront_reverse, signWord_reverse]
  by_cases good : Avoids pattern010 word ∧ Avoids patternLongZeroRun word ∧ Avoids patternPairedOnes word <;> simp [good]

def onesCount : Word → Nat
  | [] => 0
  | false :: word => onesCount word
  | true :: word => onesCount word + 1

theorem signWord_eq_by_parity (word : Word) :
    signWord word = if onesCount word % 2 = 0 then 1 else -1 := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    cases bit with
    | false => exact ih
    | true =>
      rcases Nat.mod_two_eq_zero_or_one (onesCount word) with even | odd
      · have nextOdd : (onesCount word + 1) % 2 ≠ 0 := by omega
        simp [signWord, onesCount, ih, even, nextOdd]
      · have nextEven : (onesCount word + 1) % 2 = 0 := by omega
        simp [signWord, onesCount, ih, odd, nextEven]

private noncomputable def countParity (words : List Word) (r : Nat) : Nat :=
  (keep (fun word => avoidsAll word ∧ onesCount word % 2 = r) words).length

noncomputable def evenAvoiderCount (n : Nat) : Nat := countParity (binaryWords n) 0
noncomputable def oddAvoiderCount (n : Nat) : Nat := countParity (binaryWords n) 1

private theorem signedSum_eq_counts (words : List Word) :
    intSum (fun word => if avoidsAll word then signWord word else 0) words =
      (countParity words 0 : Int) - (countParity words 1 : Int) := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp only [intSum, ih, countParity, keep, List.filter_cons]
    by_cases accepted : avoidsAll word
    · rcases Nat.mod_two_eq_zero_or_one (onesCount word) with even | odd
      · simp [accepted, even, signWord_eq_by_parity, Int.ofNat_add]
        omega
      · simp [accepted, odd, signWord_eq_by_parity, Int.ofNat_add]
        omega
    · simp [accepted]

theorem avoidanceImbalance_eq_count_difference (n : Nat) :
    avoidanceImbalance n = (evenAvoiderCount n : Int) - (oddAvoiderCount n : Int) :=
  signedSum_eq_counts (binaryWords n)

/-- Exact shifted recurrence for the signed avoidance counts, for every length. -/
theorem count_difference_recurrence (n : Nat) :
    recurrenceResidual (fun k => (evenAvoiderCount k : Int) - (oddAvoiderCount k : Int)) n = 0 := by
  simp only [recurrenceResidual, ← avoidanceImbalance_eq_count_difference, avoidanceImbalance_eq_total]
  exact total_recurrence n

end ThreeForbiddenCubic

#print axioms ThreeForbiddenCubic.runFront_semantics
#print axioms ThreeForbiddenCubic.count_difference_recurrence
