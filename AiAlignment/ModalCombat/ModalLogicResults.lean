import Foundation.ProvabilityLogic.Formula
import Foundation.ProvabilityLogic.Arithmetic.Interpret
import Foundation.FirstOrder.Incompleteness.Definability
import AiAlignment.ModalCombat.Agent

namespace AiAlignment.ModalCombat

open FFL.FirstOrder Sentence
open FFL.ProvabilityLogic Formula

/-! ### Lemma 4.5 -/
/-- Lemma 4.5. Proves that if φ is a modal formula and ψ₁,ψ₁′,⋯,ψₙ,ψₙ′ are arithmetic formulae
such that PA ⊢ ψᵢ ↔ ψ′ᵢ for all i, then PA ⊢ φ(ψ₁, ⋯, ψₙ) ↔ φ(ψ₁′, ⋯, ψₙ′). -/
lemma lemma_4_5 {k : ℕ} (φ : Formula (Fin k)) (f1 f2 : Realization (Fin k) ℒₒᵣ)
    (h : ∀ i, (𝗣𝗔 ⊢ f1.val i 🡘 f2.val i)) :
    𝗣𝗔 ⊢ f1 𝗣𝗔 φ 🡘 f2 𝗣𝗔 φ := by
  induction φ generalizing f1 f2 with
  | atom i =>
    exact h i
  | falsum =>
    simp only [standardInterpret, interpret]
    exact FFL.Entailment.E_id
  | imp φ1 φ2 ih1 ih2 =>
    simp only [standardInterpret, interpret]
    exact FFL.Entailment.ECC_of_E_of_E
      (ih1 f1 f2 h)
      (ih2 f1 f2 h)
  | box φ ih =>
    simp only [standardInterpret, interpret]
    have h1 := ih f1 f2 h
    have h2 := FFL.FirstOrder.ProvabilityAbstraction.Provability.ext
      (𝔅 := 𝗣𝗔.standardProvability) h1
    exact FFL.Entailment.WeakerThan.pbl h2

/-! ### Behaviorally Equivalent and Behavioral agents. -/
/- Behaviorally equivalent agents are agents that cooperate with the same set of agents,
and behavioral agents are agents that treat all cliques of behaviorally equivalent agents
equally. -/

/-- A slight modification of Lemma 4.5. Required due to our formalization of a modal agent's
structure. -/
lemma lemma_4_5_modification {k : ℕ} (φ : Formula (Option (Fin k)))
    (f1 f2 : Realization (Option (Fin k)) ℒₒᵣ)
    (h : ∀ i, (𝗣𝗔 ⊢ f1.val i 🡘 f2.val i)) :
    𝗣𝗔 ⊢ f1 𝗣𝗔 φ 🡘 f2 𝗣𝗔 φ := by
  induction φ generalizing f1 f2 with
  | atom i =>
    exact h i
  | falsum =>
    simp only [standardInterpret, interpret]
    exact FFL.Entailment.E_id
  | imp φ1 φ2 ih1 ih2 =>
    simp only [standardInterpret, interpret]
    exact FFL.Entailment.ECC_of_E_of_E
      (ih1 f1 f2 h)
      (ih2 f1 f2 h)
  | box φ ih =>
    simp only [standardInterpret, interpret]
    have h1 := ih f1 f2 h
    have h2 := FFL.FirstOrder.ProvabilityAbstraction.Provability.ext
      (𝔅 := 𝗣𝗔.standardProvability) h1
    exact FFL.Entailment.WeakerThan.pbl h2

/- The abstract idea of "applying" an agent to another agent. 'app X Y' should be thought
of as producing the sentence "X cooperates with Y". This allows for us to consider the
modal logic associated with abstract agents that are not necessarially modal themselves. -/
variable {AbstractAgent : Type*}
  (app : AbstractAgent → AbstractAgent → Sentence ℒₒᵣ)
  (agentsAreAgents : Agent → AbstractAgent)

def behaviorallyEquivalent (X Y : AbstractAgent) : Prop :=
  ∀ W, 𝗣𝗔 ⊢ (app X W) 🡘 (app Y W)

def behavioralAgent (X : AbstractAgent) : Prop :=
  ∀ Y Z, behaviorallyEquivalent app Y Z → 𝗣𝗔 ⊢ (app X Y) 🡘 (app X Z)

/- We now need to bridge the above abstract definition of an application to the concrete
structure we impose on our modal agents in Agent.lean. This definition considers the actions
that our abstract opponent can be proven to take on us and our subagents, as per the paper's
definition of a modal agent. -/
def agentApplication (X : Agent) (W : AbstractAgent) :
    Realization (Option (Fin X.arity)) ℒₒᵣ :=
  ⟨fun a => app W (agentsAreAgents (X.target a))⟩

variable
  (semiAbstractCombat : ∀ X W, 𝗣𝗔 ⊢ app (agentsAreAgents X) W 🡘
    (agentApplication app agentsAreAgents X W) 𝗣𝗔 X.φ)

/- Theorem 4.8: All modal agents are behavioral. -/
include semiAbstractCombat in
theorem theorem_4_8 {X : Agent} : behavioralAgent app (agentsAreAgents X) := by
  intro Y Z h
  have h1 := semiAbstractCombat X Y
  have h2 := semiAbstractCombat X Z
  refine FFL.Entailment.E_trans h1 ?_
  refine FFL.Entailment.E_trans ?_ (FFL.Entailment.E_symm h2)
  exact
    lemma_4_5_modification X.φ (agentApplication app agentsAreAgents X Y)
      (agentApplication app agentsAreAgents X Z) fun i ↦ h (agentsAreAgents (X.target i))

end AiAlignment.ModalCombat
