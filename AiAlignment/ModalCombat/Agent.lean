import Foundation.ProvabilityLogic.Formula

/-!
# Modal agents and modal combat

Formalization of the modal-agent framework of
Barasz, Christiano, Fallenstein, Herreshoff, LaVictoire, Yudkowsky,
*Robust Cooperation in the Prisoner's Dilemma: Program Equilibrium via Provability Logic*
(arXiv:1401.5577), Section 4.

A modal agent of rank `k` (paper, §4) is a fully modalized formula `φ(p, q₁, …, qₙ)` together with
modal agents `Y₁, …, Yₙ` of smaller rank, such that against any opponent `Z`

  `[X(Z) = C] ↔ φ([Z(X) = C], [Z(Y₁) = C], …, [Z(Yₙ) = C])`.

We represent this as an inductive type: the atom `none` stands for `[Z(X) = C]` ("the opponent
cooperates with me") and `some i` for `[Z(Yᵢ) = C]`. Rank is nesting depth, so the paper's
induction on rank becomes structural induction.

## Line-model evaluation

On the descending line of worlds `n ≻ n - 1 ≻ ⋯ ≻ 0`, `□A` holds at `n` iff `A` holds at every
`m < n`. Because agent formulas are fully modalized, the outcome of `X` vs `Y` at world `n` only
depends on outcomes at worlds `m < n`, so it can be computed by recursion on `n`. This is the
evaluation used by the paper's authors in their checker, and `play` below is computable, so concrete
match-ups can be settled with `decide`.

In `AiAlignment.ModalCombat.Kripke` we show `play n X Y` is exactly what any finite GL Kripke
model satisfying the combat equations forces at worlds of rank `n`.
-/

namespace AiAlignment.ModalCombat

open FFL.ProvabilityLogic Formula

instance Formula.decidableModalizedIn {α : Type*} [DecidableEq α] (p : α) :
    (A : Formula α) → Decidable (A.ModalizedIn p)
  | #a => inferInstanceAs (Decidable (a ≠ p))
  | ⊥ => isTrue trivial
  | A 🡒 B =>
    have := Formula.decidableModalizedIn p A
    have := Formula.decidableModalizedIn p B
    inferInstanceAs (Decidable (_ ∧ _))
  | □_ => isTrue trivial

/-- A modal agent: a fully modalized formula over "the opponent cooperates with me" (`none`) and
"the opponent cooperates with sub-agent `i`" (`some i`), together with its sub-agents. -/
inductive Agent where
  | mk (k : ℕ) (subs : Fin k → Agent) (φ : Formula (Option (Fin k))) (hφ : φ.Modalized)

namespace Agent

/-- Number of sub-agents referenced. -/
def arity : Agent → ℕ
  | mk k _ _ _ => k

/-- The sub-agents referenced. -/
def subs : (X : Agent) → Fin X.arity → Agent
  | mk _ subs _ _ => subs

/-- The agent's defining formula. -/
def φ : (X : Agent) → Formula (Option (Fin X.arity))
  | mk _ _ φ _ => φ

lemma modalized : (X : Agent) → X.φ.Modalized
  | mk _ _ _ hφ => hφ

/-- The agent an atom of `X.φ` asks the opponent to play against: `none` is `X` itself, `some i`
is the `i`-th sub-agent. -/
def target (X : Agent) : Option (Fin X.arity) → Agent
  | none => X
  | some i => X.subs i

/-- The rank of an agent (paper, §4): `0` if it references no sub-agents, otherwise one more than
the maximal rank of its sub-agents. -/
def rank : Agent → ℕ
  | mk 0 _ _ _ => 0
  | mk (_ + 1) subs _ _ => (Finset.univ.sup fun i ↦ (subs i).rank) + 1

end Agent

/-! ### Evaluating formulas on the line -/

/-- Truth of `A` at world `n` of the line `n ≻ n - 1 ≻ ⋯ ≻ 0`, where atom `a` has value `v a m`
at world `m`. -/
def evalAt {α : Type*} (v : α → ℕ → Bool) : ℕ → Formula α → Bool
  | n, #a => v a n
  | _, ⊥ => false
  | n, A 🡒 B => !evalAt v n A || evalAt v n B
  | n, □A => (List.range n).all fun m ↦ evalAt v m A

section evalAt

variable {α : Type*} {v w : α → ℕ → Bool} {n : ℕ} {A B : Formula α}

@[simp] lemma evalAt_atom {a : α} : evalAt v n (#a) = v a n := rfl
@[simp] lemma evalAt_bot : evalAt v n ⊥ = false := rfl
@[simp] lemma evalAt_imp : evalAt v n (A 🡒 B) = (!evalAt v n A || evalAt v n B) := rfl
@[simp] lemma evalAt_box : evalAt v n (□A) = true ↔ ∀ m < n, evalAt v m A = true := by
  simp [evalAt]
@[simp] lemma evalAt_top : evalAt v n ⊤ = true := rfl
@[simp] lemma evalAt_neg : evalAt v n (∼A) = !evalAt v n A := by
  change (!evalAt v n A || false) = _; simp
@[simp] lemma evalAt_and : evalAt v n (A ⋏ B) = (evalAt v n A && evalAt v n B) := by
  change (!(!evalAt v n A || (!evalAt v n B || false)) || false) = _
  cases evalAt v n A <;> cases evalAt v n B <;> rfl
@[simp] lemma evalAt_or : evalAt v n (A ⋎ B) = (evalAt v n A || evalAt v n B) := by
  change (!(!evalAt v n A || false) || evalAt v n B) = _
  cases evalAt v n A <;> rfl
@[simp] lemma evalAt_box_bot : evalAt v n (□⊥) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalAt_box, evalAt_bot, Bool.false_eq_true, imp_false, not_lt, decide_eq_true_eq]
  exact ⟨fun h ↦ Nat.le_zero.mp (h 0), fun h m ↦ h ▸ Nat.zero_le m⟩
@[simp] lemma evalAt_boxItr_bot {k : ℕ} : evalAt v n (□^[k]⊥) = decide (n < k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [boxItr_succ, evalAt_box, ih, decide_eq_true_eq]
    exact ⟨fun h ↦ by_contra fun hn ↦ by simpa using h k (by omega), fun h m hm ↦ by omega⟩

/-- `evalAt v n A` only depends on `v` at worlds `m ≤ n`. -/
lemma evalAt_congr (h : ∀ a, ∀ m ≤ n, v a m = w a m) : evalAt v n A = evalAt w n A := by
  induction A generalizing n with
  | atom a => exact h a n le_rfl
  | falsum => rfl
  | imp A B ihA ihB => simp [ihA h, ihB h]
  | box A ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [evalAt_box]
    exact forall₂_congr fun m hm ↦ by
      rw [ih fun a l hl ↦ h a l (by omega)]

/-- For a fully modalized formula, `evalAt v n A` only depends on `v` at worlds `m < n`. -/
lemma evalAt_congr_of_modalized (hA : A.Modalized) (h : ∀ a, ∀ m < n, v a m = w a m) :
    evalAt v n A = evalAt w n A := by
  induction A with
  | atom a => exact absurd rfl (hA a)
  | falsum => rfl
  | imp A B ihA ihB =>
    simp [ihA fun a ↦ (hA a).1, ihB fun a ↦ (hA a).2]
  | box A _ =>
    apply Bool.eq_iff_iff.mpr
    simp only [evalAt_box]
    exact forall₂_congr fun m hm ↦ by
      rw [evalAt_congr fun a l hl ↦ h a l (by omega)]

end evalAt

/-! ### Playing agents against each other -/

/-- `hist n X Y m` is the outcome of `X` vs `Y` at world `m`, valid for `m < n`.
Defined by structural recursion on `n` so that it reduces in the kernel. -/
def hist : ℕ → Agent → Agent → ℕ → Bool
  | 0, _, _, _ => false
  | n + 1, X, Y, m =>
    if m < n then hist n X Y m
    else evalAt (fun a l ↦ hist n Y (X.target a) l) n X.φ

/-- `play n X Y = true` iff `X` cooperates with `Y` at world `n` of the line model. -/
def play (n : ℕ) (X Y : Agent) : Bool := hist (n + 1) X Y n

lemma hist_eq_play {n m : ℕ} (h : m < n) (X Y : Agent) : hist n X Y m = play m X Y := by
  induction n generalizing m X Y with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · simp [hist, h, ih h]
    · rfl

/-- The defining equation of `play`: `X` cooperates with `Y` at world `n` iff `X.φ` holds at `n`
when each atom `a` is read as "`Y` cooperates with `X.target a`". -/
lemma play_eq (n : ℕ) (X Y : Agent) :
    play n X Y = evalAt (fun a m ↦ play m Y (X.target a)) n X.φ := by
  rw [play, hist]
  simp only [lt_irrefl, ↓reduceIte]
  exact evalAt_congr_of_modalized X.modalized fun a m hm ↦ hist_eq_play hm _ _

/-! ### Provability and truth of outcomes

For a letterless sentence `ψ`, `PA + k ⊢ ψ` iff `ψ` holds at every world of rank `≥ k`, and (for
sound `PA`) `ψ` is true in `ℕ` iff it holds at all sufficiently high worlds. The definitions below
are the line-model counterparts; connecting them to arithmetic is the job of the arithmetic bridge.
Here `PA + 0 = PA` and `PA + (k + 1) = PA + Con(PA + k)` as in the paper.
-/

/-- `X` cooperates with `Y` at every world `n ≥ k`; read `PA + k ⊢ [X(Y) = C]`. -/
def CoopFrom (k : ℕ) (X Y : Agent) : Prop := ∀ n ≥ k, play n X Y = true

/-- `X` defects against `Y` at every world `n ≥ k`; read `PA + k ⊢ [X(Y) = D]`. -/
def DefectFrom (k : ℕ) (X Y : Agent) : Prop := ∀ n ≥ k, play n X Y = false

/-- `X` (actually) cooperates with `Y`: it does so at all sufficiently high worlds. -/
def Cooperates (X Y : Agent) : Prop := ∃ k, CoopFrom k X Y

/-- `X` (actually) defects against `Y`: it does so at all sufficiently high worlds. -/
def Defects (X Y : Agent) : Prop := ∃ k, DefectFrom k X Y

lemma not_cooperates_of_defects {X Y : Agent} (h : Defects X Y) : ¬Cooperates X Y := by
  rintro ⟨k, hk⟩
  obtain ⟨l, hl⟩ := h
  simpa [hk (max k l) (le_max_left _ _)] using hl (max k l) (le_max_right _ _)

/-- `X` is unexploitable (paper, §2): no opponent defects against it while it cooperates. -/
def Unexploitable (X : Agent) : Prop := ∀ Y, Cooperates X Y → Cooperates Y X

end AiAlignment.ModalCombat
