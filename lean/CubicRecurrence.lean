import Lean

namespace ThreeForbiddenCubic

/-- Weighted counts indexed by the longest suffix that is a proper pattern prefix. -/
structure Vec where
  empty : Int
  suffix0 : Int
  suffix00 : Int
  suffix01 : Int
  suffix000 : Int
  suffix0000 : Int
  suffix0001 : Int
  suffix00000 : Int
  suffix00011 : Int
  suffix000000 : Int
  suffix000110 : Int
  suffix0000000 : Int
  suffix0001101 : Int
  suffix00000000 : Int
  suffix00011011 : Int
  suffix000000000 : Int
  suffix000110110 : Int
  deriving DecidableEq

def step (v : Vec) : Vec :=
  ⟨-v.empty - v.suffix01 - v.suffix00011 - v.suffix00011011,
   v.empty,
   v.suffix0 + v.suffix000110,
   -v.suffix0 - v.suffix00 - v.suffix000110110,
   v.suffix00,
   v.suffix000,
   -v.suffix000 - v.suffix0000 - v.suffix00000 - v.suffix000000 - v.suffix0000000 - v.suffix00000000,
   v.suffix0000,
   -v.suffix0001,
   v.suffix00000,
   v.suffix00011,
   v.suffix000000,
   -v.suffix000110,
   v.suffix0000000,
   -v.suffix0001101,
   v.suffix00000000 + v.suffix000000000,
   v.suffix00011011⟩

def dualStep (w : Vec) : Vec :=
  ⟨w.suffix0 - w.empty,
   w.suffix00 - w.suffix01,
   w.suffix000 - w.suffix01,
   0 - w.empty,
   w.suffix0000 - w.suffix0001,
   w.suffix00000 - w.suffix0001,
   0 - w.suffix00011,
   w.suffix000000 - w.suffix0001,
   w.suffix000110 - w.empty,
   w.suffix0000000 - w.suffix0001,
   w.suffix00 - w.suffix0001101,
   w.suffix00000000 - w.suffix0001,
   0 - w.suffix00011011,
   w.suffix000000000 - w.suffix0001,
   w.suffix000110110 - w.empty,
   w.suffix000000000,
   0 - w.suffix01⟩

def dot (w v : Vec) : Int :=
  w.empty * v.empty +
  w.suffix0 * v.suffix0 +
  w.suffix00 * v.suffix00 +
  w.suffix01 * v.suffix01 +
  w.suffix000 * v.suffix000 +
  w.suffix0000 * v.suffix0000 +
  w.suffix0001 * v.suffix0001 +
  w.suffix00000 * v.suffix00000 +
  w.suffix00011 * v.suffix00011 +
  w.suffix000000 * v.suffix000000 +
  w.suffix000110 * v.suffix000110 +
  w.suffix0000000 * v.suffix0000000 +
  w.suffix0001101 * v.suffix0001101 +
  w.suffix00000000 * v.suffix00000000 +
  w.suffix00011011 * v.suffix00011011 +
  w.suffix000000000 * v.suffix000000000 +
  w.suffix000110110 * v.suffix000110110

def totalRow : Vec := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩

def advance (v : Vec) : Nat → Vec
  | 0 => v
  | n + 1 => step (advance v n)

def dualAdvance (w : Vec) : Nat → Vec
  | 0 => w
  | n + 1 => dualAdvance (dualStep w) n

def initial : Vec := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def stateAt (n : Nat) : Vec := advance initial n

set_option maxHeartbeats 2000000 in
theorem dot_step (w v : Vec) : dot w (step v) = dot (dualStep w) v := by
  simp only [dot, step, dualStep, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul,
    Int.mul_neg, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
  omega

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

/-- The coefficients of the characteristic recurrence, in increasing time. -/
def recurrenceResidual (A : Nat → Int) (n : Nat) : Int :=
  A (n+17) - A (n+15) - A (n+14) + A (n+9) + A (n+8) - A (n+3) - A (n+2) + A n

set_option maxHeartbeats 2000000 in
private theorem row_recurrence (v : Vec) :
    recurrenceResidual (fun k => dot totalRow (advance v k)) 0 = 0 := by
  simp only [recurrenceResidual, Nat.zero_add, dot_advance]
  have at17 : dualAdvance totalRow 17 = ⟨8, 19, 14, -8, 8, 7, -2, 6, 1, 5, 11, 4, 2, 3, -3, 1, 7⟩ := by decide
  have at15 : dualAdvance totalRow 15 = ⟨7, 15, 11, -5, 7, 6, -1, 5, 2, 4, 9, 3, 2, 2, -1, 1, 5⟩ := by decide
  have at14 : dualAdvance totalRow 14 = ⟨5, 12, 10, -5, 6, 6, -1, 5, 1, 4, 7, 3, 1, 2, -2, 1, 4⟩ := by decide
  have at9 : dualAdvance totalRow 9 = ⟨2, 5, 4, -2, 3, 3, -1, 2, 1, 2, 3, 2, 0, 1, -1, 1, 1⟩ := by decide
  have at8 : dualAdvance totalRow 8 = ⟨2, 4, 4, -1, 3, 3, 0, 3, 1, 2, 3, 2, 1, 2, 0, 1, 1⟩ := by decide
  have at3 : dualAdvance totalRow 3 = ⟨1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0⟩ := by decide
  have at2 : dualAdvance totalRow 2 = ⟨0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 2, -1, 1, 1⟩ := by decide
  have at0 : dualAdvance totalRow 0 = ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩ := by decide
  rw [at17, at15, at14, at9, at8, at3, at2, at0]
  simp [dot]
  omega

theorem total_recurrence (n : Nat) : recurrenceResidual (fun k => dot totalRow (stateAt k)) n = 0 := by
  have residual := row_recurrence (stateAt n)
  simp [recurrenceResidual, stateAt, ← advance_add] at residual ⊢
  exact residual

end ThreeForbiddenCubic
