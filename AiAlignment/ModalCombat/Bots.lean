import AiAlignment.ModalCombat.Agent

/-!
# The standard modal agents

The agents of Barasz et al. (arXiv:1401.5577), §3–5, as modal agents, with `rfl` lemmas for their
formulas and sub-agents.
-/

namespace AiAlignment.ModalCombat

open FFL.ProvabilityLogic Formula

namespace Agent

/-- Atom "the opponent cooperates with me". -/
abbrev me {k : ℕ} : Formula (Option (Fin k)) := #none

/-- Atom "the opponent cooperates with sub-agent `i`". -/
abbrev sub {k : ℕ} (i : Fin k) : Formula (Option (Fin k)) := #(some i)

/-- `CooperateBot`: always cooperates. -/
def CB : Agent := mk 0 Fin.elim0 ⊤ (by decide)

/-- `DefectBot`: always defects. -/
def DB : Agent := mk 0 Fin.elim0 ⊥ (by decide)

/-- `FairBot`: cooperates iff it is provable that the opponent cooperates with it.
`[FB(X)] ↔ □[X(FB)]`. -/
def FB : Agent := mk 0 Fin.elim0 (□me) (by decide)

/-- `PrudentBot`: cooperates iff it is provable that the opponent cooperates with it, and provable
in `PA + 1` that the opponent defects against `DefectBot`.
`[PB(X)] ↔ □[X(PB)] ∧ □(¬□⊥ → ¬[X(DB)])`. -/
def PB : Agent := mk 1 ![DB] (□me ⋏ □(∼□⊥ 🡒 ∼sub 0)) (by decide)

/-- `TrollBot`: cooperates iff it is provable that the opponent cooperates with `DefectBot`. -/
def TrollBot : Agent := mk 1 ![DB] (□sub 0) (by decide)

/-- `JustBot`: cooperates iff it is provable that the opponent cooperates with `FairBot`.
Behaviourally equivalent to `FairBot`, but of rank 1. -/
def JustBot : Agent := mk 1 ![FB] (□sub 0) (by decide)

/-- `DiamondBot`: cooperates iff it is consistent with `PA` that the opponent cooperates with it.
`[DiamondBot(X)] ↔ ◇[X(DiamondBot)]`, i.e. `¬□¬[X(DiamondBot)]`. Not one of the paper's agents:
it is the counterexample to a step of footnote 9 (see `AiAlignment.ModalCombat.Optimality`), and,
read as an agent of the coordination game, the leader for convention B. -/
def DiamondBot : Agent := mk 0 Fin.elim0 (∼□(∼me)) (by decide)

lemma modalizedIn_boxItr_bot {α : Type*} {p : α} (K : ℕ) :
    (□^[K](⊥ : Formula α)).ModalizedIn p := by
  cases K with
  | zero => trivial
  | succ K => rw [boxItr_succ]; trivial

/-- `WaitFairBot_K`: defects if `PA + K` is inconsistent (in the paper's convention), otherwise
cooperates iff `PA + K` proves the opponent cooperates with it.
`[WFB_K(X)] ↔ ¬□^K⊥ ∧ □(¬□^K⊥ → [X(WFB_K)])`. -/
def WaitFB (K : ℕ) : Agent :=
  mk 0 Fin.elim0 (∼□^[K]⊥ ⋏ □(∼□^[K]⊥ 🡒 me))
    (fun _ ↦ by simp [ModalizedIn, modalizedIn_boxItr_bot])

@[simp] lemma CB_φ : CB.φ = ⊤ := rfl
@[simp] lemma DB_φ : DB.φ = ⊥ := rfl
@[simp] lemma FB_φ : FB.φ = □me := rfl
@[simp] lemma FB_target (a) : FB.target a = FB := by rcases a with _ | ⟨_, ⟨⟩⟩; rfl
@[simp] lemma PB_φ : PB.φ = □me ⋏ □(∼□⊥ 🡒 ∼sub (⟨0, Nat.one_pos⟩ : Fin PB.arity)) := rfl
@[simp] lemma PB_target_none : PB.target none = PB := rfl
@[simp] lemma PB_target_some (i : Fin PB.arity) : PB.target (some i) = DB := by
  obtain ⟨_ | _, h⟩ := i
  · rfl
  · exact absurd h (by change ¬(_ < 1); omega)
@[simp] lemma TrollBot_φ : TrollBot.φ = □sub (⟨0, Nat.one_pos⟩ : Fin TrollBot.arity) := rfl
@[simp] lemma TrollBot_target_some (i : Fin TrollBot.arity) : TrollBot.target (some i) = DB := by
  obtain ⟨_ | _, h⟩ := i
  · rfl
  · exact absurd h (by change ¬(_ < 1); omega)
@[simp] lemma JustBot_φ : JustBot.φ = □sub (⟨0, Nat.one_pos⟩ : Fin JustBot.arity) := rfl
@[simp] lemma JustBot_target_some (i : Fin JustBot.arity) : JustBot.target (some i) = FB := by
  obtain ⟨_ | _, h⟩ := i
  · rfl
  · exact absurd h (by change ¬(_ < 1); omega)
@[simp] lemma DiamondBot_φ : DiamondBot.φ = ∼□(∼me) := rfl
@[simp] lemma DiamondBot_target (a) : DiamondBot.target a = DiamondBot := by
  rcases a with _ | ⟨_, ⟨⟩⟩; rfl
@[simp] lemma WaitFB_φ (K : ℕ) : (WaitFB K).φ = ∼□^[K]⊥ ⋏ □(∼□^[K]⊥ 🡒 me) := rfl
@[simp] lemma WaitFB_target (K : ℕ) (a) : (WaitFB K).target a = WaitFB K := by
  rcases a with _ | ⟨_, ⟨⟩⟩; rfl

end Agent

end AiAlignment.ModalCombat
