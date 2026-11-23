import Foundation.ProvabilityLogic.Formula
import Foundation.ProvabilityLogic.Arithmetic.Interpret
import Foundation.FirstOrder.Incompleteness.Definability

namespace AiAlignment.ModalCombat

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

end AiAlignment.ModalCombat
