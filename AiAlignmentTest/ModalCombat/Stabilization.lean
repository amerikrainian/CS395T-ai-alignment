import AiAlignment.ModalCombat.Bots
import AiAlignment.ModalCombat.Stabilization

/-!
# Outcomes of the standard agents, decided

Regression tests that `Cooperates` and `Defects` are decidable by reduction: each instance
evaluates `play` at world `stabBound X Y`.
-/

namespace AiAlignment.ModalCombat

open Agent

example : Cooperates FB FB := by decide
example : Cooperates FB CB := by decide
example : Defects FB DB := by decide
example : Cooperates PB FB := by decide
example : Cooperates FB PB := by decide
example : Defects PB CB := by decide
example : Defects PB DB := by decide
example : Cooperates PB PB := by decide
example : stabBound PB PB = 6 := by decide
example : PB ≠ FB := by decide

end AiAlignment.ModalCombat
