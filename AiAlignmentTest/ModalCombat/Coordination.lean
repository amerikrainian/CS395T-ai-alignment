import AiAlignment.ModalCombat.Coordination

/-!
# Coordination-game and §5 match-ups, by computation

Regression tests that the new agents reduce in the kernel. Each case is one world of a general
theorem in `AiAlignment.ModalCombat.Coordination` or `AiAlignment.ModalCombat.Optimality`.
Reading: `true` is action A (cooperate), `false` is action B (defect).
-/

namespace AiAlignment.ModalCombat

open Agent

/-- Two leaders swap from world 1 on (`LeadA_LeadB_swap`). -/
example : play 0 FB LeadB = true ∧ play 0 LeadB FB = false ∧
    play 4 FB LeadB = false ∧ play 4 LeadB FB = true := by decide
/-- A follower coordinates with both leaders (`FollowA_LeadA`, `FollowA_LeadB`). -/
example : play 4 FollowA FB = true ∧ play 4 FB FollowA = true ∧
    play 4 FollowA LeadB = true ∧ play 4 LeadB FollowA = true := by decide
example : play 4 FollowB FB = false ∧ play 4 FB FollowB = false ∧
    play 4 FollowB LeadB = false ∧ play 4 LeadB FollowB = false := by decide
/-- Two followers swap from world 2 on (`FollowA_FollowB_swap`). -/
example : play 1 FollowA FollowB = true ∧ play 1 FollowB FollowA = false ∧
    play 4 FollowA FollowB = false ∧ play 4 FollowB FollowA = true := by decide
/-- The contrarian miscoordinates with FairBot (`no_universal_coordinator`). -/
example : play 5 FB (Contra 3) ≠ play 5 (Contra 3) FB := by decide
example : play 5 FollowA (Contra 3) ≠ play 5 (Contra 3) FollowA := by decide
/-- DiamondBot defects against DefectBot but ends up cooperating with `WaitFairBot_2`, which
defects against it (`DiamondBot_vs_WaitFB`). -/
example : play 4 DiamondBot DB = false ∧ play 2 DiamondBot (WaitFB 2) = false ∧
    play 4 DiamondBot (WaitFB 2) = true ∧ play 4 (WaitFB 2) DiamondBot = false := by decide
/-- The separating probe for PrudentBot and FairBot against CooperateBot. -/
example : play 4 (probe CB 2 false) PB = true ∧ play 4 (probe CB 2 false) FB = false := by decide

end AiAlignment.ModalCombat
