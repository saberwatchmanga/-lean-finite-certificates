import TwentyFourBounds
import TwentyFiveStarsTwentyFourLines

namespace PentagramTwentyFourIncrement

open OMA.S_oeis_a356252

/-- Only the two extremal values can violate the increment at 24. -/
theorem counterexample_iff : ¬ minLines 25 ≤ minLines 24 + 2 ↔
    minLines 24 = 21 ∧ minLines 25 = 24 := by
  have low := PentagramTwentyFourBounds.minimum_twenty_four_bounds.1
  have high := TwentyFiveStarsTwentyFourLines.minimum
  omega

theorem of_not_twenty_one_lines (exclusion : ¬ CanDraw 24 21) :
    minLines 25 ≤ minLines 24 + 2 := by
  by_contra failure
  obtain ⟨minimum, _⟩ := counterexample_iff.mp failure
  have drawing : CanDraw 24 (minLines 24) :=
    Nat.sInf_mem (s := {k | CanDraw 24 k}) ⟨23, TwentyFourStarsTwentyThreeLines.canDraw⟩
  exact exclusion (minimum ▸ drawing)

end PentagramTwentyFourIncrement

#print axioms PentagramTwentyFourIncrement.counterexample_iff
#print axioms PentagramTwentyFourIncrement.of_not_twenty_one_lines
