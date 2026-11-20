import AiAlignment.ModalCombat.Paper
import AiAlignment.ModalCombat.Stabilization

/-!
# Program equilibrium

The paper's title promises *program equilibrium*, but the paper never states a Nash-equilibrium
theorem: here it is made explicit.

Each player submits a modal agent; the payoff is that of the Prisoner's Dilemma outcome the two
agents actually reach (`Cooperates` / `Defects`, which by stabilization is always one of the two).
For any payoffs `T > R > P > S`, a pair of unexploitable agents that cooperate with each other is a
Nash equilibrium among modal agents: against an unexploitable opponent no agent can get more than
`R`. So FairBot–FairBot, PrudentBot–PrudentBot and FairBot–PrudentBot are program equilibria, while
CooperateBot–CooperateBot is not.
-/

namespace AiAlignment.ModalCombat

open Agent

/-- Prisoner's Dilemma payoffs `T > R > P > S` (temptation, reward, punishment), in any
linear order. -/
structure PDPayoffs (α : Type*) [LinearOrder α] where
  /-- Temptation: defect against a cooperator. -/
  T : α
  /-- Reward: mutual cooperation. -/
  R : α
  /-- Punishment: mutual defection. -/
  P : α
  /-- Sucker: cooperate against a defector. -/
  S : α
  hTR : R < T
  hRP : P < R
  hPS : S < P

variable {α : Type*} [LinearOrder α] (g : PDPayoffs α)

/-- The payoff to `X` when `X` plays `Y`, read off the outcome they actually reach. -/
def payoff (X Y : Agent) : α :=
  if Cooperates X Y then (if Cooperates Y X then g.R else g.S)
  else (if Cooperates Y X then g.T else g.P)

/-- `(X, Y)` is a Nash equilibrium of the game in which each player submits a modal agent: neither
player gains by switching to any other modal agent. -/
def IsNash (X Y : Agent) : Prop :=
  (∀ X', payoff g X' Y ≤ payoff g X Y) ∧ ∀ Y', payoff g Y' X ≤ payoff g Y X

variable {g}

lemma payoff_of_coop_coop {X Y : Agent} (h₁ : Cooperates X Y) (h₂ : Cooperates Y X) :
    payoff g X Y = g.R := by
  simp [payoff, h₁, h₂]

/-- Against an unexploitable opponent, no agent gets more than the reward `R`. -/
theorem payoff_le_R_of_unexploitable {Y : Agent} (hY : Unexploitable Y) (X : Agent) :
    payoff g X Y ≤ g.R := by
  have := g.hTR; have := g.hRP; have := g.hPS
  unfold payoff
  by_cases h₁ : Cooperates X Y <;> by_cases h₂ : Cooperates Y X
  · simp [h₁, h₂]
  · simp only [h₁, h₂, ↓reduceIte]; exact (this.trans g.hRP).le
  · exact absurd (hY X h₂) h₁
  · simp only [h₁, h₂, ↓reduceIte]; exact g.hRP.le

/-- Two unexploitable agents that cooperate with each other form a program equilibrium. -/
theorem isNash_of_unexploitable {X Y : Agent} (hX : Unexploitable X) (hY : Unexploitable Y)
    (hXY : Cooperates X Y) (hYX : Cooperates Y X) : IsNash g X Y :=
  ⟨fun X' ↦ (payoff_of_coop_coop (g := g) hXY hYX) ▸ payoff_le_R_of_unexploitable hY X',
    fun Y' ↦ (payoff_of_coop_coop (g := g) hYX hXY) ▸ payoff_le_R_of_unexploitable hX Y'⟩

/-- **Program equilibrium.** For any Prisoner's Dilemma payoffs,
FairBot–FairBot, PrudentBot–PrudentBot and FairBot–PrudentBot are Nash equilibria among modal
agents. -/
theorem program_equilibrium :
    IsNash g FB FB ∧ IsNash g PB PB ∧ IsNash g FB PB ∧ IsNash g PB FB :=
  ⟨isNash_of_unexploitable FB_unexploitable FB_unexploitable ⟨0, FB_coop_FB⟩ ⟨0, FB_coop_FB⟩,
    isNash_of_unexploitable PB_unexploitable PB_unexploitable ⟨0, PB_coop_PB⟩ ⟨0, PB_coop_PB⟩,
    isNash_of_unexploitable FB_unexploitable PB_unexploitable ⟨0, PB_FB_coop.2⟩ ⟨0, PB_FB_coop.1⟩,
    isNash_of_unexploitable PB_unexploitable FB_unexploitable ⟨0, PB_FB_coop.1⟩ ⟨0, PB_FB_coop.2⟩⟩

/-- Mutual CooperateBot is not an equilibrium: DefectBot exploits CooperateBot. -/
theorem not_isNash_CB_CB : ¬IsNash g CB CB := fun h ↦ by
  have h' := h.1 DB
  simp only [payoff, show Cooperates CB CB from ⟨0, fun _ _ ↦ play_CB _ _⟩,
    show ¬Cooperates DB CB from not_cooperates_of_defects ⟨0, fun _ _ ↦ play_DB _ _⟩,
    ↓reduceIte] at h'
  exact absurd h' (not_le.mpr g.hTR)

/-- Why PrudentBot rather than FairBot? -/
theorem payoff_PB_CB_gt_payoff_FB_CB : payoff g FB CB < payoff g PB CB := by
  have hPB : ¬Cooperates PB CB := not_cooperates_of_defects ⟨2, PB_defect_CB⟩
  simp only [payoff, hPB, show Cooperates FB CB from ⟨0, FB_coop_CB⟩,
    show Cooperates CB FB from ⟨0, fun _ _ ↦ play_CB _ _⟩,
    show Cooperates CB PB from ⟨0, fun _ _ ↦ play_CB _ _⟩, ↓reduceIte]
  exact g.hTR

end AiAlignment.ModalCombat
