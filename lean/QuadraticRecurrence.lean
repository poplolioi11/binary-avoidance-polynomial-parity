import Lean

namespace TwoForbiddenQuadratic

/-- Counts in order of suffixes ε, 0, 00, 01, 000, 0000, 00000,
000001, 0000011 and 00000110. -/
structure Vec where
  e : Int
  zero : Int
  zeroZero : Int
  zeroOne : Int
  zerosThree : Int
  zerosFour : Int
  zerosFive : Int
  zerosFiveOne : Int
  zerosFiveOnesTwo : Int
  zerosFiveOnesTwoZero : Int
  deriving DecidableEq

def step (v : Vec) : Vec :=
  ⟨-v.e - v.zeroOne - v.zerosFiveOnesTwo, v.e, v.zero,
    -v.zero - v.zeroZero - v.zerosThree - v.zerosFour - v.zerosFiveOnesTwoZero,
    v.zeroZero, v.zerosThree, v.zerosFour + v.zerosFive,
    -v.zerosFive, -v.zerosFiveOne, v.zerosFiveOnesTwo⟩

def dualStep (w : Vec) : Vec :=
  ⟨w.zero - w.e, w.zeroZero - w.zeroOne, w.zerosThree - w.zeroOne, -w.e,
    w.zerosFour - w.zeroOne, w.zerosFive - w.zeroOne, w.zerosFive - w.zerosFiveOne,
    -w.zerosFiveOnesTwo, w.zerosFiveOnesTwoZero - w.e, -w.zeroOne⟩

def dot (w v : Vec) : Int :=
  w.e * v.e + w.zero * v.zero + w.zeroZero * v.zeroZero + w.zeroOne * v.zeroOne +
    w.zerosThree * v.zerosThree + w.zerosFour * v.zerosFour + w.zerosFive * v.zerosFive +
    w.zerosFiveOne * v.zerosFiveOne + w.zerosFiveOnesTwo * v.zerosFiveOnesTwo +
    w.zerosFiveOnesTwoZero * v.zerosFiveOnesTwoZero

def totalRow : Vec := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
def incrementRow : Vec := ⟨16, 33, 20, -15, 6, -9, -25, 2, -2, 14⟩
def invariantRow : Vec := ⟨1, 2, 1, -1, 0, -1, -2, 0, 0, 1⟩

def advance (v : Vec) : Nat → Vec
  | 0 => v
  | n + 1 => step (advance v n)

def dualAdvance (w : Vec) : Nat → Vec
  | 0 => w
  | n + 1 => dualAdvance (dualStep w) n

def initial : Vec := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def stateAt (n : Nat) : Vec := advance initial n

theorem dot_step (w v : Vec) : dot w (step v) = dot (dualStep w) v := by
  simp [dot, step, dualStep, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem dot_advance (w v : Vec) (n : Nat) :
    dot w (advance v n) = dot (dualAdvance w n) v := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simpa only [advance, dualAdvance, dot_step] using ih (dualStep w)

theorem advance_add (v : Vec) (n k : Nat) :
    advance v (n + k) = advance (advance v n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (advance v (n + k)) = step (advance (advance v n) k)
    rw [ih]

theorem dualAdvance_add (w : Vec) (n k : Nat) :
    dualAdvance w (n + k) = dualAdvance (dualAdvance w n) k := by
  induction n generalizing w with
  | zero => simp [dualAdvance]
  | succ n ih => simpa [Nat.succ_add, dualAdvance] using ih (dualStep w)

private theorem dual_total_thirty :
    dualAdvance totalRow 30 = ⟨17, 34, 21, -14, 7, -8, -24, 3, -1, 15⟩ := by
  have afterFive : dualAdvance totalRow 5 = ⟨1, 2, 2, 0, 2, 1, 1, 1, 0, 1⟩ := by decide
  have afterTen : dualAdvance ⟨1, 2, 2, 0, 2, 1, 1, 1, 0, 1⟩ 5 =
      ⟨3, 5, 4, -1, 3, 1, -1, 1, 0, 2⟩ := by decide
  have afterFifteen : dualAdvance ⟨3, 5, 4, -1, 3, 1, -1, 1, 0, 2⟩ 5 =
      ⟨5, 10, 7, -3, 4, 0, -4, 2, 0, 4⟩ := by decide
  have afterTwenty : dualAdvance ⟨5, 10, 7, -3, 4, 0, -4, 2, 0, 4⟩ 5 =
      ⟨8, 16, 11, -6, 5, -2, -9, 2, -1, 7⟩ := by decide
  have afterTwentyFive : dualAdvance ⟨8, 16, 11, -6, 5, -2, -9, 2, -1, 7⟩ 5 =
      ⟨12, 24, 15, -10, 6, -5, -16, 2, -1, 10⟩ := by decide
  have afterThirty : dualAdvance ⟨12, 24, 15, -10, 6, -5, -16, 2, -1, 10⟩ 5 =
      ⟨17, 34, 21, -14, 7, -8, -24, 3, -1, 15⟩ := by decide
  change dualAdvance totalRow (((((5 + 5) + 5) + 5) + 5) + 5) = _
  simp only [dualAdvance_add, afterFive, afterTen, afterFifteen, afterTwenty,
    afterTwentyFive, afterThirty]

theorem thirtyStepDifference (v : Vec) :
    dot totalRow (advance v 30) = dot totalRow v + dot incrementRow v := by
  rw [dot_advance, dual_total_thirty]
  simp [dot, totalRow, incrementRow]
  omega

theorem increment_step (v : Vec) :
    dot incrementRow (step v) = dot incrementRow v + dot invariantRow v := by
  rw [dot_step]
  simp [dot, dualStep, incrementRow, invariantRow]
  omega

theorem invariant_step (v : Vec) : dot invariantRow (step v) = dot invariantRow v := by
  rw [dot_step]
  rfl

theorem invariant_stateAt (n : Nat) : dot invariantRow (stateAt n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change dot invariantRow (step (stateAt n)) = 1
    rw [invariant_step, ih]

theorem increment_stateAt (n : Nat) : dot incrementRow (stateAt n) = (n : Int) + 16 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change dot incrementRow (step (stateAt n)) = (n.succ : Int) + 16
    rw [increment_step, invariant_stateAt, ih]
    omega

theorem total_stateAt_add_thirty (n : Nat) :
    dot totalRow (stateAt (n + 30)) = dot totalRow (stateAt n) + (n : Int) + 16 := by
  change dot totalRow (advance initial (n + 30)) = dot totalRow (stateAt n) + (n : Int) + 16
  rw [advance_add, thirtyStepDifference, ← stateAt, increment_stateAt]
  omega

end TwoForbiddenQuadratic
