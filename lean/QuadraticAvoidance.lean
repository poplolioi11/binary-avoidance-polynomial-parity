import QuadraticLanguage
import QuadraticRecurrence

namespace TwoForbiddenQuadratic

open ParityWord

private def noCounts : Vec := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def addCounts (u v : Vec) : Vec :=
  ⟨u.e + v.e, u.zero + v.zero, u.zeroZero + v.zeroZero, u.zeroOne + v.zeroOne,
    u.zerosThree + v.zerosThree, u.zerosFour + v.zerosFour, u.zerosFive + v.zerosFive,
    u.zerosFiveOne + v.zerosFiveOne, u.zerosFiveOnesTwo + v.zerosFiveOnesTwo,
    u.zerosFiveOnesTwoZero + v.zerosFiveOnesTwoZero⟩

private theorem addCounts_exchange (a b c d : Vec) :
    addCounts (addCounts a b) (addCounts c d) = addCounts (addCounts a c) (addCounts b d) := by
  simp [addCounts, Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem step_addCounts (u v : Vec) :
    step (addCounts u v) = addCounts (step u) (step v) := by
  simp [step, addCounts, Int.neg_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]

private theorem dot_total_addCounts (u v : Vec) :
    dot totalRow (addCounts u v) = dot totalRow u + dot totalRow v := by
  simp [dot, totalRow, addCounts, Int.add_assoc, Int.add_left_comm, Int.add_comm]

private def oneState (state : SuffixState) (value : Int) : Vec :=
  match state with
  | .empty => ⟨value, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .zero => ⟨0, value, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | .zeroZero => ⟨0, 0, value, 0, 0, 0, 0, 0, 0, 0⟩
  | .zeroOne => ⟨0, 0, 0, value, 0, 0, 0, 0, 0, 0⟩
  | .zerosThree => ⟨0, 0, 0, 0, value, 0, 0, 0, 0, 0⟩
  | .zerosFour => ⟨0, 0, 0, 0, 0, value, 0, 0, 0, 0⟩
  | .zerosFive => ⟨0, 0, 0, 0, 0, 0, value, 0, 0, 0⟩
  | .zerosFiveOne => ⟨0, 0, 0, 0, 0, 0, 0, value, 0, 0⟩
  | .zerosFiveOnesTwo => ⟨0, 0, 0, 0, 0, 0, 0, 0, value, 0⟩
  | .zerosFiveOnesTwoZero => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, value⟩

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

noncomputable local instance decideQuadratic (p : Prop) : Decidable p := Classical.propDecidable p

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

private def avoidsBoth (word : Word) : Prop :=
  Avoids pattern010 word ∧ Avoids pattern000001100 word

/-- The signed sum over all words of length `n` that avoid `010` and `000001100`. -/
noncomputable def avoidanceImbalance (n : Nat) : Int :=
  intSum (fun word => if avoidsBoth word then signWord word else 0) (binaryWords n)

theorem avoidanceImbalance_eq_total (n : Nat) :
    avoidanceImbalance n = dot totalRow (stateAt n) := by
  rw [← aggregate_frontWords, total_aggregate, frontWords_eq_reverse, intSum_map]
  unfold avoidanceImbalance
  refine intSum_congr _ _ _ (fun word _ => ?_)
  simp only [avoidsBoth, validFront_reverse, signWord_reverse]
  by_cases good : Avoids pattern010 word ∧ Avoids pattern000001100 word <;> simp [good]

theorem avoidanceImbalance_add_thirty (n : Nat) :
    avoidanceImbalance (n + 30) = avoidanceImbalance n + (n : Int) + 16 := by
  simp only [avoidanceImbalance_eq_total, total_stateAt_add_thirty]

theorem avoidanceImbalance_initial : avoidanceImbalance 0 = 1 := by
  rw [avoidanceImbalance_eq_total]
  decide

theorem avoidanceImbalance_steps (n k : Nat) :
    avoidanceImbalance (n + 30 * k) =
      avoidanceImbalance n + (n : Int) * (k : Int) + 15 * (k : Int) * (k : Int) + (k : Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, avoidanceImbalance_add_thirty, ih]
    have castIndex : ((n + 30 * k : Nat) : Int) = (n : Int) + 30 * (k : Int) := by
      simp [Int.ofNat_add, Int.ofNat_mul]
    rw [castIndex, Int.ofNat_succ]
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
    omega

theorem avoidanceImbalance_multiples_of_thirty (k : Nat) :
    avoidanceImbalance (30 * k) = 15 * (k : Int) * (k : Int) + (k : Int) + 1 := by
  have recurrence := avoidanceImbalance_steps 0 k
  simp only [Nat.zero_add, Int.ofNat_zero, Int.zero_mul, Int.add_zero, avoidanceImbalance_initial] at recurrence
  rw [recurrence]
  omega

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
  (keep (fun word => avoidsBoth word ∧ onesCount word % 2 = r) words).length

noncomputable def evenAvoiderCount (n : Nat) : Nat := countParity (binaryWords n) 0
noncomputable def oddAvoiderCount (n : Nat) : Nat := countParity (binaryWords n) 1

private theorem signedSum_eq_counts (words : List Word) :
    intSum (fun word => if avoidsBoth word then signWord word else 0) words =
      (countParity words 0 : Int) - (countParity words 1 : Int) := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    simp only [intSum, ih, countParity, keep, List.filter_cons]
    by_cases accepted : avoidsBoth word
    · rcases Nat.mod_two_eq_zero_or_one (onesCount word) with even | odd
      · simp [accepted, even, signWord_eq_by_parity, Int.ofNat_add]
        omega
      · simp [accepted, odd, signWord_eq_by_parity, Int.ofNat_add]
        omega
    · simp [accepted]

theorem avoidanceImbalance_eq_count_difference (n : Nat) :
    avoidanceImbalance n = (evenAvoiderCount n : Int) - (oddAvoiderCount n : Int) :=
  signedSum_eq_counts (binaryWords n)

/-- Exact recurrence for the difference of the two actual parity counts. -/
theorem count_difference_add_thirty (n : Nat) :
    (evenAvoiderCount (n + 30) : Int) - (oddAvoiderCount (n + 30) : Int) =
      (evenAvoiderCount n : Int) - (oddAvoiderCount n : Int) + (n : Int) + 16 := by
  rw [← avoidanceImbalance_eq_count_difference, ← avoidanceImbalance_eq_count_difference,
    avoidanceImbalance_add_thirty]

theorem count_difference_steps (n k : Nat) :
    (evenAvoiderCount (n + 30 * k) : Int) - (oddAvoiderCount (n + 30 * k) : Int) =
      (evenAvoiderCount n : Int) - (oddAvoiderCount n : Int) + (n : Int) * (k : Int) +
        15 * (k : Int) * (k : Int) + (k : Int) := by
  rw [← avoidanceImbalance_eq_count_difference, ← avoidanceImbalance_eq_count_difference,
    avoidanceImbalance_steps]

theorem count_difference_multiples_of_thirty (k : Nat) :
    (evenAvoiderCount (30 * k) : Int) - (oddAvoiderCount (30 * k) : Int) =
      15 * (k : Int) * (k : Int) + (k : Int) + 1 := by
  rw [← avoidanceImbalance_eq_count_difference, avoidanceImbalance_multiples_of_thirty]

end TwoForbiddenQuadratic
