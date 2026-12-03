import CubicAvoidance

namespace ThreeForbiddenCubic

set_option maxHeartbeats 5000000 in
private theorem total_row_after_period :
    dualAdvance totalRow 210 = ⟨8037, 16185, 8485, -7924, 676, 566, -115, 455, 118, 343, 8155, 230, 218, 116, -218, 1, 7816⟩ := by
  have chunk1 : dualAdvance totalRow 7 =
      ⟨1, 3, 3, -1, 3, 2, -1, 2, 0, 2, 2, 1, 0, 1, -1, 1, 1⟩ := by decide
  have chunk2 : dualAdvance ⟨1, 3, 3, -1, 3, 2, -1, 2, 0, 2, 2, 1, 0, 1, -1, 1, 1⟩ 7 =
      ⟨5, 12, 10, -5, 6, 6, -1, 5, 1, 4, 7, 3, 1, 2, -2, 1, 4⟩ := by decide
  have chunk3 : dualAdvance ⟨5, 12, 10, -5, 6, 6, -1, 5, 1, 4, 7, 3, 1, 2, -2, 1, 4⟩ 7 =
      ⟨15, 31, 22, -13, 11, 10, -2, 8, 3, 6, 17, 5, 3, 2, -2, 1, 11⟩ := by decide
  have chunk4 : dualAdvance ⟨15, 31, 22, -13, 11, 10, -2, 8, 3, 6, 17, 5, 3, 2, -2, 1, 11⟩ 7 =
      ⟨31, 63, 42, -27, 18, 15, -3, 13, 4, 10, 34, 7, 5, 4, -4, 1, 25⟩ := by decide
  have chunk5 : dualAdvance ⟨31, 63, 42, -27, 18, 15, -3, 13, 4, 10, 34, 7, 5, 4, -4, 1, 25⟩ 7 =
      ⟨54, 112, 71, -49, 26, 22, -4, 19, 5, 14, 60, 10, 8, 6, -7, 1, 47⟩ := by decide
  have chunk6 : dualAdvance ⟨54, 112, 71, -49, 26, 22, -4, 19, 5, 14, 60, 10, 8, 6, -7, 1, 47⟩ 7 =
      ⟨87, 180, 110, -81, 35, 30, -6, 24, 7, 19, 94, 13, 10, 7, -10, 1, 77⟩ := by decide
  have chunk7 : dualAdvance ⟨87, 180, 110, -81, 35, 30, -6, 24, 7, 19, 94, 13, 10, 7, -10, 1, 77⟩ 7 =
      ⟨131, 270, 161, -125, 45, 38, -9, 31, 8, 24, 140, 16, 12, 8, -14, 1, 117⟩ := by decide
  have chunk8 : dualAdvance ⟨131, 270, 161, -125, 45, 38, -9, 31, 8, 24, 140, 16, 12, 8, -14, 1, 117⟩ 7 =
      ⟨189, 387, 227, -180, 57, 49, -10, 40, 11, 30, 200, 21, 17, 11, -17, 1, 171⟩ := by decide
  have chunk9 : dualAdvance ⟨189, 387, 227, -180, 57, 49, -10, 40, 11, 30, 200, 21, 17, 11, -17, 1, 171⟩ 7 =
      ⟨262, 534, 308, -249, 71, 60, -12, 49, 14, 37, 275, 26, 22, 13, -20, 1, 239⟩ := by decide
  have chunk10 : dualAdvance ⟨262, 534, 308, -249, 71, 60, -12, 49, 14, 37, 275, 26, 22, 13, -20, 1, 239⟩ 7 =
      ⟨350, 713, 406, -335, 86, 72, -15, 59, 16, 45, 366, 30, 26, 16, -26, 1, 323⟩ := by decide
  have chunk11 : dualAdvance ⟨350, 713, 406, -335, 86, 72, -15, 59, 16, 45, 366, 30, 26, 16, -26, 1, 323⟩ 7 =
      ⟨455, 928, 523, -439, 102, 86, -18, 70, 18, 53, 475, 36, 31, 19, -32, 1, 424⟩ := by decide
  have chunk12 : dualAdvance ⟨455, 928, 523, -439, 102, 86, -18, 70, 18, 53, 475, 36, 31, 19, -32, 1, 424⟩ 7 =
      ⟨581, 1182, 660, -562, 119, 101, -21, 81, 22, 62, 603, 42, 36, 21, -37, 1, 543⟩ := by decide
  have chunk13 : dualAdvance ⟨581, 1182, 660, -562, 119, 101, -21, 81, 22, 62, 603, 42, 36, 21, -37, 1, 543⟩ 7 =
      ⟨728, 1478, 819, -706, 138, 116, -25, 94, 25, 71, 753, 48, 42, 24, -43, 1, 683⟩ := by decide
  have chunk14 : dualAdvance ⟨728, 1478, 819, -706, 138, 116, -25, 94, 25, 71, 753, 48, 42, 24, -43, 1, 683⟩ 7 =
      ⟨898, 1821, 1003, -871, 159, 134, -27, 109, 29, 82, 927, 56, 50, 29, -49, 1, 847⟩ := by decide
  have chunk15 : dualAdvance ⟨898, 1821, 1003, -871, 159, 134, -27, 109, 29, 82, 927, 56, 50, 29, -49, 1, 847⟩ 7 =
      ⟨1092, 2213, 1211, -1061, 181, 152, -31, 123, 33, 93, 1125, 63, 57, 32, -56, 1, 1034⟩ := by decide
  have chunk16 : dualAdvance ⟨1092, 2213, 1211, -1061, 181, 152, -31, 123, 33, 93, 1125, 63, 57, 32, -56, 1, 1034⟩ 7 =
      ⟨1311, 2656, 1446, -1278, 204, 171, -36, 138, 36, 105, 1348, 70, 63, 36, -65, 1, 1246⟩ := by decide
  have chunk17 : dualAdvance ⟨1311, 2656, 1446, -1278, 204, 171, -36, 138, 36, 105, 1348, 70, 63, 36, -65, 1, 1246⟩ 7 =
      ⟨1558, 3155, 1710, -1522, 228, 192, -40, 155, 40, 117, 1600, 79, 71, 40, -73, 1, 1485⟩ := by decide
  have chunk18 : dualAdvance ⟨1558, 3155, 1710, -1522, 228, 192, -40, 155, 40, 117, 1600, 79, 71, 40, -73, 1, 1485⟩ 7 =
      ⟨1836, 3713, 2004, -1794, 254, 214, -44, 172, 46, 130, 1881, 88, 80, 44, -80, 1, 1753⟩ := by decide
  have chunk19 : dualAdvance ⟨1836, 3713, 2004, -1794, 254, 214, -44, 172, 46, 130, 1881, 88, 80, 44, -80, 1, 1753⟩ 7 =
      ⟨2144, 4333, 2330, -2097, 282, 236, -49, 191, 50, 144, 2194, 97, 89, 49, -89, 1, 2052⟩ := by decide
  have chunk20 : dualAdvance ⟨2144, 4333, 2330, -2097, 282, 236, -49, 191, 50, 144, 2194, 97, 89, 49, -89, 1, 2052⟩ 7 =
      ⟨2484, 5019, 2690, -2432, 311, 261, -53, 211, 55, 159, 2540, 107, 99, 55, -99, 1, 2384⟩ := by decide
  have chunk21 : dualAdvance ⟨2484, 5019, 2690, -2432, 311, 261, -53, 211, 55, 159, 2540, 107, 99, 55, -99, 1, 2384⟩ 7 =
      ⟨2858, 5773, 3084, -2802, 341, 286, -59, 230, 60, 174, 2919, 117, 108, 59, -109, 1, 2748⟩ := by decide
  have chunk22 : dualAdvance ⟨2858, 5773, 3084, -2802, 341, 286, -59, 230, 60, 174, 2919, 117, 108, 59, -109, 1, 2748⟩ 7 =
      ⟨3268, 6598, 3515, -3208, 372, 312, -65, 251, 65, 190, 3334, 127, 117, 64, -120, 1, 3147⟩ := by decide
  have chunk23 : dualAdvance ⟨3268, 6598, 3515, -3208, 372, 312, -65, 251, 65, 190, 3334, 127, 117, 64, -120, 1, 3147⟩ 7 =
      ⟨3716, 7499, 3985, -3650, 405, 340, -70, 274, 71, 206, 3788, 139, 129, 70, -130, 1, 3584⟩ := by decide
  have chunk24 : dualAdvance ⟨3716, 7499, 3985, -3650, 405, 340, -70, 274, 71, 206, 3788, 139, 129, 70, -130, 1, 3584⟩ 7 =
      ⟨4204, 8479, 4495, -4130, 440, 369, -75, 297, 78, 224, 4281, 151, 141, 76, -140, 1, 4060⟩ := by decide
  have chunk25 : dualAdvance ⟨4204, 8479, 4495, -4130, 440, 369, -75, 297, 78, 224, 4281, 151, 141, 76, -140, 1, 4060⟩ 7 =
      ⟨4731, 9540, 5046, -4652, 476, 398, -82, 321, 83, 242, 4815, 162, 152, 82, -153, 1, 4576⟩ := by decide
  have chunk26 : dualAdvance ⟨4731, 9540, 5046, -4652, 476, 398, -82, 321, 83, 242, 4815, 162, 152, 82, -153, 1, 4576⟩ 7 =
      ⟨5300, 10686, 5641, -5216, 513, 430, -88, 346, 89, 261, 5391, 175, 164, 89, -166, 1, 5134⟩ := by decide
  have chunk27 : dualAdvance ⟨5300, 10686, 5641, -5216, 513, 430, -88, 346, 89, 261, 5391, 175, 164, 89, -166, 1, 5134⟩ 7 =
      ⟨5914, 11920, 6280, -5824, 551, 462, -95, 371, 96, 280, 6011, 188, 176, 94, -178, 1, 5734⟩ := by decide
  have chunk28 : dualAdvance ⟨5914, 11920, 6280, -5824, 551, 462, -95, 371, 96, 280, 6011, 188, 176, 94, -178, 1, 5734⟩ 7 =
      ⟨6574, 13245, 6966, -6477, 591, 495, -102, 398, 103, 300, 6677, 201, 189, 101, -191, 1, 6380⟩ := by decide
  have chunk29 : dualAdvance ⟨6574, 13245, 6966, -6477, 591, 495, -102, 398, 103, 300, 6677, 201, 189, 101, -191, 1, 6380⟩ 7 =
      ⟨7281, 14666, 7701, -7176, 633, 530, -108, 427, 110, 321, 7392, 216, 204, 109, -204, 1, 7074⟩ := by decide
  have chunk30 : dualAdvance ⟨7281, 14666, 7701, -7176, 633, 530, -108, 427, 110, 321, 7392, 216, 204, 109, -204, 1, 7074⟩ 7 =
      ⟨8037, 16185, 8485, -7924, 676, 566, -115, 455, 118, 343, 8155, 230, 218, 116, -218, 1, 7816⟩ := by decide
  change dualAdvance totalRow (7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7) = _
  simp only [dualAdvance_add, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8,
    chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16,
    chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24,
    chunk25, chunk26, chunk27, chunk28, chunk29, chunk30]

private def differenceRow : Vec := ⟨8036, 16184, 8484, -7925, 675, 565, -116, 454, 117, 342, 8154, 229, 217, 115, -219, 0, 7815⟩
private def slopeRow : Vec := ⟨112, 225, 116, -111, 6, 5, -1, 4, 1, 3, 113, 2, 2, 1, -2, 0, 110⟩
private def unitRow : Vec := ⟨1, 2, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩


private theorem period_difference (v : Vec) :
    dot totalRow (advance v 210) = dot totalRow v + dot differenceRow v := by
  rw [dot_advance, total_row_after_period]
  simp only [dot, totalRow, differenceRow, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  omega

private theorem difference_step (v : Vec) :
    dot differenceRow (step v) = dot differenceRow v + dot slopeRow v := by
  rw [dot_step]
  simp only [dot, dualStep, differenceRow, slopeRow, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  omega

private theorem slope_step (v : Vec) :
    dot slopeRow (step v) = dot slopeRow v + dot unitRow v := by
  rw [dot_step]
  simp only [dot, dualStep, slopeRow, unitRow, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add]
  omega

private theorem unit_value (n : Nat) : dot unitRow (stateAt n) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change dot unitRow (step (stateAt n)) = 1
    rw [dot_step]
    exact ih

private theorem slope_value (n : Nat) : dot slopeRow (stateAt n) = (n : Int) + 112 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change dot slopeRow (step (stateAt n)) = ((n + 1 : Nat) : Int) + 112
    rw [slope_step, unit_value, ih, Int.ofNat_add]
    omega

private theorem difference_value (n : Nat) :
    2 * dot differenceRow (stateAt n) = (n : Int) * ((n : Int) + 223) + 16072 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2 * dot differenceRow (step (stateAt n)) =
      ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) + 223) + 16072
    rw [difference_step, slope_value, Int.ofNat_add]
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul] at ih ⊢
    omega

private theorem total_two_hundred_ten (n : Nat) :
    dot totalRow (stateAt (n + 210)) = dot totalRow (stateAt n) + dot differenceRow (stateAt n) := by
  simpa only [stateAt, advance_add] using period_difference (stateAt n)

/-- Twice the exact 210-step difference of the actual parity imbalance. -/
theorem count_difference_add_210 (n : Nat) :
    2 * (((evenAvoiderCount (n + 210) : Int) - (oddAvoiderCount (n + 210) : Int)) -
        ((evenAvoiderCount n : Int) - (oddAvoiderCount n : Int))) =
      (n : Int) * ((n : Int) + 223) + 16072 := by
  rw [← avoidanceImbalance_eq_count_difference, ← avoidanceImbalance_eq_count_difference]
  simp only [avoidanceImbalance_eq_total, total_two_hundred_ten]
  have exactDifference := difference_value n
  omega

end ThreeForbiddenCubic

#print axioms ThreeForbiddenCubic.count_difference_add_210
