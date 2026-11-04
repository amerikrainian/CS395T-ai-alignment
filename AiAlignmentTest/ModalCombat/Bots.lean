import AiAlignment.ModalCombat.Bots

/-!
# Line-model outcomes of the standard agents, by computation

Regression tests that `play` reduces in the kernel, so `decide` settles concrete match-ups. Each
case is a single world of a general theorem in `AiAlignment.ModalCombat.Paper`.
-/

namespace AiAlignment.ModalCombat

open Agent

example : play 6 FB FB = true := by decide
example : play 6 PB PB = true := by decide
example : play 6 PB FB = true := by decide
example : play 6 FB PB = true := by decide
example : play 6 PB DB = false := by decide
example : play 6 FB DB = false := by decide
example : play 6 FB CB = true := by decide
/-- PrudentBot defects against CooperateBot from world 2 on (`PA + 2` proves it, paper Thm 3.2). -/
example : play 1 PB CB = true ∧ play 2 PB CB = false := by decide

end AiAlignment.ModalCombat
