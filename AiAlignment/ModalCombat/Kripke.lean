import AiAlignment.ModalCombat.Agent
import Foundation.ProvabilityLogic.Kripke.FiniteLineModel

/-!
# Kripke semantics of modal combat

Let the atom `(X, Y) : Agent × Agent` stand for `[X(Y) = C]`. The *combat equation* for `X`
against `Y` is the paper's defining biconditional for modal agents,

  `[X(Y)] ↔ φ_X([Y(X)], [Y(X₁)], …, [Y(Xₙ)])`.

We show that in **any** finite GL Kripke model in which all combat equations hold everywhere,
the truth of `[X(Y)]` at a world depends only on its rank, and equals `play (rank x) X Y`
(`forces_iff_play`). So the outcome of modal combat is determined uniquely by GL semantics, and
`play` computes it. Conversely the line model valued by `play` satisfies every combat equation
(`lineModel_forces_combatEq`), so the equations are consistent at every height.
-/

namespace AiAlignment.ModalCombat

open FFL.ProvabilityLogic Formula Kripke Model Model.World

/-! ### Forcing versus line evaluation -/

section

variable {κ α β : Type*} [Nonempty κ] {M : Model κ β} [Fintype M.World] [M.IsGL]
  {τ : Substitution α β} {v : α → ℕ → Bool}

/-- If every atom's substitution instance is forced at worlds of rank `< R` exactly according to
`v`, then the same holds for every formula. -/
lemma forces_subst_iff_evalAt {R : ℕ}
    (h : ∀ z : M.World, z.rank < R → ∀ a, (z ⊩ τ a ↔ v a z.rank = true)) (A : Formula α) :
    ∀ y : M.World, y.rank < R → (y ⊩ A⟦τ⟧ ↔ evalAt v y.rank A = true) := by
  induction A with
  | atom a => exact fun y hy ↦ h y hy a
  | falsum => simp
  | imp A B ihA ihB =>
    intro y hy
    simp only [subst_imp, forces_imp, ihA y hy, ihB y hy, evalAt_imp, Bool.or_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_true]
  | box A ih =>
    intro y hy
    simp only [subst_box, forces_box, evalAt_box]
    constructor
    · intro H m hm
      obtain ⟨z, Ryz, rfl⟩ := exists_rel_rank_eq_of_lt hm
      exact (ih z ((rank_lt_of_rel Ryz).trans hy)).mp (H z Ryz)
    · intro H z Ryz
      exact (ih z ((rank_lt_of_rel Ryz).trans hy)).mpr (H _ (rank_lt_of_rel Ryz))

/-- For a fully modalized formula, it suffices to know the atoms strictly below `y`. -/
lemma forces_subst_iff_evalAt_of_modalized {A : Formula α} (hA : A.Modalized) (y : M.World)
    (h : ∀ z : M.World, z.rank < y.rank → ∀ a, (z ⊩ τ a ↔ v a z.rank = true)) :
    y ⊩ A⟦τ⟧ ↔ evalAt v y.rank A = true := by
  induction A with
  | atom a => exact absurd rfl (hA a)
  | falsum => simp
  | imp A B ihA ihB =>
    simp only [subst_imp, forces_imp, ihA fun a ↦ (hA a).1, ihB fun a ↦ (hA a).2, evalAt_imp,
      Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_true]
  | box A _ =>
    simp only [subst_box, forces_box, evalAt_box]
    constructor
    · intro H m hm
      obtain ⟨z, Ryz, rfl⟩ := exists_rel_rank_eq_of_lt hm
      exact (forces_subst_iff_evalAt h A z (rank_lt_of_rel Ryz)).mp (H z Ryz)
    · intro H z Ryz
      exact (forces_subst_iff_evalAt h A z (rank_lt_of_rel Ryz)).mpr (H _ (rank_lt_of_rel Ryz))

end

/-! ### Combat equations -/

/-- Read the atoms of `X.φ` when `X` faces `Y`: atom `a` becomes `[Y(X.target a)]`. -/
def combatSubst (X Y : Agent) : Substitution (Option (Fin X.arity)) (Agent × Agent) :=
  fun a ↦ #(Y, X.target a)

/-- The combat equation `[X(Y)] ↔ φ_X([Y(X)], [Y(X₁)], …, [Y(Xₙ)])`. -/
def combatEq (X Y : Agent) : Formula (Agent × Agent) :=
  #(X, Y) 🡘 X.φ⟦combatSubst X Y⟧

/-- In any finite GL model satisfying all combat
equations, `[X(Y)]` holds at `x` iff `X` cooperates with `Y` at line world `rank x`. -/
theorem forces_iff_play {κ : Type*} [Nonempty κ] {M : Model κ (Agent × Agent)}
    [Fintype M.World] [M.IsGL] (hM : ∀ (x : M.World) X Y, x ⊩ combatEq X Y)
    (x : M.World) (X Y : Agent) : x ⊩ #(X, Y) ↔ play x.rank X Y = true := by
  suffices ∀ n, ∀ x : M.World, x.rank = n → ∀ X Y, (x ⊩ #(X, Y) ↔ play n X Y = true) from
    this _ x rfl X Y
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro x rfl X Y
    rw [forces_iff.mp (hM x X Y), play_eq]
    exact forces_subst_iff_evalAt_of_modalized X.modalized x fun z hz _ ↦ ih _ hz z rfl _ _

/-! ### The line model of combat -/

/-- The line `n ≻ ⋯ ≻ 0` with `[X(Y)]` true at `m` iff `play m X Y`. -/
abbrev lineModel (n : ℕ) : Model (Fin (n + 1)) (Agent × Agent) where
  Rel' x y := y < x
  Val' x p := play x p.1 p.2 = true

instance (n : ℕ) : (lineModel n).IsFiniteGL where
  trans _ _ _ h₁ h₂ := lt_trans h₂ h₁
  irrefl _ := lt_irrefl _

@[simp]
lemma lineModel_rank {n : ℕ} (x : (lineModel n).World) : x.rank = x :=
  finiteLineModel.rank_eq (n := n) (α := Agent × Agent) x

/-- The line model valued by `play` satisfies every combat equation. -/
theorem lineModel_forces_combatEq (n : ℕ) (x : (lineModel n).World) (X Y : Agent) :
    x ⊩ combatEq X Y := by
  rw [combatEq, forces_iff, forces_atom, forces_subst_iff_evalAt_of_modalized X.modalized x
    (v := fun a m ↦ play m Y (X.target a)) fun z _ _ ↦ by simp [combatSubst]]
  rw [lineModel_rank, ← play_eq]

end AiAlignment.ModalCombat
