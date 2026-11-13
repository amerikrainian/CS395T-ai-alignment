import AiAlignment.ModalCombat.Agent

/-!
# Stabilization of modal combat

Every match-up settles: `play n X Y` is constant from an explicit, computable world
`stabBound X Y` on. Hence every pair of modal agents either `Cooperates` or `Defects`, the
outcome is already provable in `PA + stabBound X Y`, and `Cooperates X Y` is decidable.

## Proof

On the line, `□B` holds at `n + 1` iff it holds at `n` and `B` holds at `n`, so once a boxed
formula fails it fails forever. Let `D` be a list of agents closed under taking sub-agents (and
containing `X` and `Y`), and consider, for every pair `(P, Q)` from `D` and every boxed
subformula `□B` of `P.φ`, the truth of `□B` at world `n` when `P` plays `Q`. Call this the
*state* at `n`; it has `stabBound`-many entries, and the number of true entries never increases.

* `play n P Q` is a function of the state at `n` (`P.φ` is fully modalized).
* The state at `n + 1` is a function of the state at `n` (`□B` at `n + 1` is `□B ∧ B` at `n`,
  and the atoms of `B` are outcomes `play n Q (P.target a)` of pairs from `D`).

So as soon as the count of true entries fails to drop, the state, and with it every outcome
among `D`, is fixed forever; and it can drop at most `stabBound` times.
-/

namespace AiAlignment.ModalCombat

open FFL.ProvabilityLogic Formula

/-! ### Boxed subformulas -/

/-- `boxSubs A` lists `B` for every occurrence of `□B` in `A`, nested occurrences included. -/
def boxSubs {α : Type*} : Formula α → List (Formula α)
  | #_ => []
  | ⊥ => []
  | A 🡒 B => boxSubs A ++ boxSubs B
  | □A => A :: boxSubs A

section boxSubs

variable {α : Type*} {v : α → ℕ → Bool} {n n' : ℕ} {A B : Formula α}

lemma boxSubs_subset_of_mem (h : B ∈ boxSubs A) : boxSubs B ⊆ boxSubs A := by
  induction A with
  | atom => simp [boxSubs] at h
  | falsum => simp [boxSubs] at h
  | imp A C ihA ihC =>
    simp only [boxSubs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact List.Subset.trans (ihA h) (List.subset_append_left _ _)
    · exact List.Subset.trans (ihC h) (List.subset_append_right _ _)
  | box A ih =>
    simp only [boxSubs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact List.subset_cons_self _ _
    · exact List.Subset.trans (ih h) (List.subset_cons_self _ _)

lemma evalAt_box_succ : evalAt v (n + 1) (□A) = (evalAt v n (□A) && evalAt v n A) := by
  simp [evalAt, List.range_succ]

/-- The value of `A` at a world is determined by the values there of the atoms that occur in `A`
outside every box, and of the boxed subformulas of `A`. -/
lemma evalAt_eq_of_boxSubs (hat : ∀ a, ¬A.ModalizedIn a → v a n = v a n')
    (hbox : ∀ B ∈ boxSubs A, evalAt v n (□B) = evalAt v n' (□B)) :
    evalAt v n A = evalAt v n' A := by
  induction A with
  | atom a => exact hat a fun h ↦ h rfl
  | falsum => rfl
  | imp A B ihA ihB =>
    rw [evalAt_imp, evalAt_imp,
      ihA (fun a h ↦ hat a fun h' ↦ h h'.1) fun C hC ↦ hbox C (by simp [boxSubs, hC]),
      ihB (fun a h ↦ hat a fun h' ↦ h h'.2) fun C hC ↦ hbox C (by simp [boxSubs, hC])]
  | box A _ => exact hbox A (by simp [boxSubs])

end boxSubs

/-! ### Closed lists of agents -/

namespace Agent

/-! We need decidable equality of agents to deduplicate `family` and reduce bounds on what
`decide` is willing to compute: the bound `boxTotal D` grows with the square of the length of `D`,
and evaluating `play n` takes time exponential in `n`. The deriving handler does not cover the
function-valued field `subs`, so it is written by hand; keep the recursion structural, or
`decide` can no longer reduce it. -/

/-- Decidable (structural) equality of agents. -/
def decEq : (X Y : Agent) → Decidable (X = Y)
  | mk k s φ _, mk k' s' φ' _ =>
    if h : k = k' then by
      subst h
      have : ∀ i, Decidable (s i = s' i) := fun i ↦ decEq (s i) (s' i)
      exact if hs : ∀ i, s i = s' i then
        if hp : φ = φ' then isTrue (by subst hp; rw [funext hs])
        else isFalse (by rintro ⟨⟩; exact hp rfl)
      else isFalse (by rintro ⟨⟩; exact hs fun _ ↦ rfl)
    else isFalse (by rintro ⟨⟩; exact h rfl)

instance : DecidableEq Agent := decEq

/-- `X` together with its sub-agents, their sub-agents, and so on (with repetitions). -/
def family : Agent → List Agent
  | mk k subs φ hφ => mk k subs φ hφ :: (List.finRange k).flatMap fun i ↦ (subs i).family

lemma mem_family_self (X : Agent) : X ∈ X.family := by
  cases X; simp [family]

lemma family_subset_of_mem {X P : Agent} (h : P ∈ X.family) : P.family ⊆ X.family := by
  induction X with
  | mk k subs φ hφ ih =>
    simp only [family, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at h
    rcases h with rfl | ⟨i, hi⟩
    · exact List.Subset.refl _
    · refine List.Subset.trans (ih i hi) fun Z hZ ↦ ?_
      simp only [family, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and]
      exact .inr ⟨i, hZ⟩

lemma target_mem_family {X P : Agent} (h : P ∈ X.family) (a : Option (Fin P.arity)) :
    P.target a ∈ X.family := by
  obtain _ | i := a
  · exact h
  · refine family_subset_of_mem h ?_
    obtain ⟨k, subs, φ, hφ⟩ := P
    simp only [family, target, Agent.subs, List.mem_cons, List.mem_flatMap, List.mem_finRange,
      true_and]
    exact .inr ⟨i, mem_family_self _⟩

end Agent

open Agent

/-- A list of agents is closed if it contains every agent its members ask the opponent about. -/
def Closed (D : List Agent) : Prop := ∀ P ∈ D, ∀ a, P.target a ∈ D

lemma closed_family_append (X Y : Agent) : Closed (X.family ++ Y.family) := by
  intro P hP a
  rcases List.mem_append.mp hP with h | h
  · exact List.mem_append_left _ (target_mem_family h a)
  · exact List.mem_append_right _ (target_mem_family h a)

lemma Closed.dedup {D : List Agent} (hD : Closed D) : Closed D.dedup := fun P hP a ↦
  List.mem_dedup.mpr (hD P (List.mem_dedup.mp hP) a)

/-! ### The state of the boxed subformulas -/

/-- The valuation under which `play n P Q` evaluates `P.φ`: atom `a` is "`Q` cooperates with
`P.target a`". -/
def coopVal (P Q : Agent) : Option (Fin P.arity) → ℕ → Bool := fun a m ↦ play m Q (P.target a)

lemma play_eq_evalAt (n : ℕ) (P Q : Agent) : play n P Q = evalAt (coopVal P Q) n P.φ :=
  play_eq n P Q

/-- At worlds `n` and `n'`, every boxed subformula has the same truth value, in every match-up
among the agents of `D`. -/
def BoxAgree (D : List Agent) (n n' : ℕ) : Prop :=
  ∀ P ∈ D, ∀ Q ∈ D, ∀ B ∈ boxSubs P.φ,
    evalAt (coopVal P Q) n (□B) = evalAt (coopVal P Q) n' (□B)

section BoxAgree

variable {D : List Agent} {n n' : ℕ} {P Q : Agent}

lemma BoxAgree.play_eq (h : BoxAgree D n n') (hP : P ∈ D) (hQ : Q ∈ D) :
    play n P Q = play n' P Q := by
  rw [play_eq_evalAt, play_eq_evalAt n']
  exact evalAt_eq_of_boxSubs (fun a h ↦ absurd (P.modalized a) h) (h P hP Q hQ)

lemma BoxAgree.succ (hD : Closed D) (h : BoxAgree D n n') : BoxAgree D (n + 1) (n' + 1) := by
  intro P hP Q hQ B hB
  rw [evalAt_box_succ, evalAt_box_succ, h P hP Q hQ B hB,
    evalAt_eq_of_boxSubs (fun a _ ↦ h.play_eq hQ (hD P hP a))
      fun C hC ↦ h P hP Q hQ C (boxSubs_subset_of_mem hB hC)]

lemma BoxAgree.add (hD : Closed D) (h : BoxAgree D n n') (k : ℕ) :
    BoxAgree D (n + k) (n' + k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.succ hD

end BoxAgree

/-- If `f ≤ g` pointwise on `l`, then `Σ f ≤ Σ g`, with equality only if `f = g` on `l`. -/
private lemma sum_map_le {ι : Type*} {l : List ι} {f g : ι → ℕ} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum ∧
      ((l.map g).sum ≤ (l.map f).sum → ∀ i ∈ l, f i = g i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons] at h ⊢
    obtain ⟨h₁, h₂⟩ := ih h.2
    exact ⟨by omega, fun hs ↦ ⟨by omega, h₂ (by omega)⟩⟩

/-- Number of boxed subformulas of `P.φ` true at world `n` when `P` plays `Q`. -/
def boxCountPair (P Q : Agent) (n : ℕ) : ℕ :=
  ((boxSubs P.φ).map fun B ↦ (evalAt (coopVal P Q) n (□B)).toNat).sum

/-- Number of boxed subformulas true at world `n`, over all match-ups among the agents of `D`. -/
def boxCount (D : List Agent) (n : ℕ) : ℕ :=
  (D.map fun P ↦ (D.map fun Q ↦ boxCountPair P Q n).sum).sum

/-- Number of boxed subformulas over all match-ups among the agents of `D`. -/
def boxTotal (D : List Agent) : ℕ := (D.map fun P ↦ D.length * (boxSubs P.φ).length).sum

section boxCount

variable {D : List Agent} {n : ℕ}

private lemma toNat_box_succ_le {α : Type*} {v : α → ℕ → Bool} {B : Formula α} (n : ℕ) :
    (evalAt v (n + 1) (□B)).toNat ≤ (evalAt v n (□B)).toNat := by
  rw [evalAt_box_succ]; cases evalAt v n (□B) <;> cases evalAt v n B <;> simp

private lemma boxCountPair_succ_le (P Q : Agent) (n : ℕ) :
    boxCountPair P Q (n + 1) ≤ boxCountPair P Q n :=
  (sum_map_le fun _ _ ↦ toNat_box_succ_le n).1

private lemma boxCount_mid_succ_le (D : List Agent) (P : Agent) (n : ℕ) :
    (D.map fun Q ↦ boxCountPair P Q (n + 1)).sum ≤ (D.map fun Q ↦ boxCountPair P Q n).sum :=
  (sum_map_le fun Q _ ↦ boxCountPair_succ_le P Q n).1

lemma boxCount_succ_le (D : List Agent) (n : ℕ) : boxCount D (n + 1) ≤ boxCount D n :=
  (sum_map_le fun P _ ↦ boxCount_mid_succ_le D P n).1

lemma boxCount_le (D : List Agent) (n : ℕ) : boxCount D n ≤ boxTotal D := by
  have hpair (P Q : Agent) : boxCountPair P Q n ≤ (boxSubs P.φ).length := by
    unfold boxCountPair
    induction boxSubs P.φ with
    | nil => simp
    | cons B l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := Bool.toNat_le (evalAt (coopVal P Q) n (□B))
      omega
  refine (sum_map_le fun P _ ↦ ?_).1
  calc (D.map fun Q ↦ boxCountPair P Q n).sum
      ≤ (D.map fun _ ↦ (boxSubs P.φ).length).sum := (sum_map_le fun Q _ ↦ hpair P Q).1
    _ = D.length * (boxSubs P.φ).length := by simp

/-- If no boxed subformula fails between worlds `n` and `n + 1`, the state is the same there. -/
lemma boxAgree_of_boxCount_eq (h : boxCount D (n + 1) = boxCount D n) :
    BoxAgree D (n + 1) n := by
  intro P hP Q hQ B hB
  have hP' := (sum_map_le fun P _ ↦ boxCount_mid_succ_le D P n).2 h.ge P hP
  have hQ' := (sum_map_le fun Q _ ↦ boxCountPair_succ_le P Q n).2 hP'.ge Q hQ
  have hB' := (sum_map_le fun _ _ ↦ toNat_box_succ_le n).2 hQ'.ge B hB
  revert hB'
  cases evalAt (coopVal P Q) (n + 1) (□B) <;> cases evalAt (coopVal P Q) n (□B) <;> simp

end boxCount

/-- A non-increasing sequence of naturals starting at most `T` stalls at some step `n ≤ T`. -/
private lemma exists_stall {c : ℕ → ℕ} {T : ℕ} (hc : ∀ n, c (n + 1) ≤ c n) (h0 : c 0 ≤ T) :
    ∃ n ≤ T, c (n + 1) = c n := by
  by_contra! H
  have key : ∀ n ≤ T + 1, c n + n ≤ T := by
    intro n hn
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have := H n (by omega)
      have := hc n
      have := ih (by omega)
      omega
  have := key (T + 1) le_rfl
  omega

/-! ### Stabilization -/

/-- Among the agents of a closed list `D`, every match-up is constant from world `boxTotal D`
on. -/
theorem play_stable_of_closed {D : List Agent} (hD : Closed D) {P Q : Agent} (hP : P ∈ D)
    (hQ : Q ∈ D) {m : ℕ} (hm : boxTotal D ≤ m) : play m P Q = play (boxTotal D) P Q := by
  obtain ⟨n, hn, hstall⟩ := exists_stall (boxCount_succ_le D) (boxCount_le D 0)
  have hagree := boxAgree_of_boxCount_eq hstall
  have key (k : ℕ) : play (n + k) P Q = play n P Q := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, ← add_assoc]
      exact (by simpa [Nat.add_right_comm] using hagree.add hD k : BoxAgree D _ _).play_eq hP hQ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hn.trans hm)
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hn
  rw [key, hk', key]

/-- The world from which the match-up of `X` against `Y` is settled: the number of boxed
subformulas over all match-ups among `X`, `Y` and their (iterated) sub-agents. -/
def stabBound (X Y : Agent) : ℕ := boxTotal (X.family ++ Y.family).dedup

/-- **Stabilization.** `X` vs `Y` has the same outcome at every world `m ≥ stabBound X Y`. -/
theorem play_stable (X Y : Agent) {m : ℕ} (hm : stabBound X Y ≤ m) :
    play m X Y = play (stabBound X Y) X Y :=
  play_stable_of_closed (closed_family_append X Y).dedup
    (List.mem_dedup.mpr (List.mem_append_left _ (mem_family_self X)))
    (List.mem_dedup.mpr (List.mem_append_right _ (mem_family_self Y))) hm

section outcomes

variable {X Y : Agent}

/-- `X` cooperates with `Y` iff it does so at world `stabBound X Y`. -/
theorem cooperates_iff_play : Cooperates X Y ↔ play (stabBound X Y) X Y = true := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨_, fun m hm ↦ (play_stable X Y hm).trans h⟩⟩
  rw [← play_stable X Y (le_max_left _ k)]
  exact hk _ (le_max_right _ _)

/-- `X` defects against `Y` iff it does so at world `stabBound X Y`. -/
theorem defects_iff_play : Defects X Y ↔ play (stabBound X Y) X Y = false := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ⟨_, fun m hm ↦ (play_stable X Y hm).trans h⟩⟩
  rw [← play_stable X Y (le_max_left _ k)]
  exact hk _ (le_max_right _ _)

/-- If `X` cooperates with `Y`, then `PA + stabBound X Y` proves it. -/
theorem cooperates_iff_coopFrom : Cooperates X Y ↔ CoopFrom (stabBound X Y) X Y :=
  ⟨fun h _ hm ↦ (play_stable X Y hm).trans (cooperates_iff_play.mp h), fun h ↦ ⟨_, h⟩⟩

/-- If `X` defects against `Y`, then `PA + stabBound X Y` proves it. -/
theorem defects_iff_defectFrom : Defects X Y ↔ DefectFrom (stabBound X Y) X Y :=
  ⟨fun h _ hm ↦ (play_stable X Y hm).trans (defects_iff_play.mp h), fun h ↦ ⟨_, h⟩⟩

/-- Every match-up has an outcome: `X` either cooperates with or defects against `Y`. -/
theorem cooperates_or_defects (X Y : Agent) : Cooperates X Y ∨ Defects X Y := by
  rw [cooperates_iff_play, defects_iff_play]
  cases play (stabBound X Y) X Y <;> simp

theorem not_cooperates_iff_defects : ¬Cooperates X Y ↔ Defects X Y :=
  ⟨(cooperates_or_defects X Y).resolve_left, not_cooperates_of_defects⟩

theorem not_defects_iff_cooperates : ¬Defects X Y ↔ Cooperates X Y := by
  rw [← not_cooperates_iff_defects, not_not]

instance (X Y : Agent) : Decidable (Cooperates X Y) :=
  decidable_of_iff _ cooperates_iff_play.symm

instance (X Y : Agent) : Decidable (Defects X Y) :=
  decidable_of_iff _ defects_iff_play.symm

/-- Unexploitability in the paper's form (§2): no opponent `Y` has `X(Y) = C` and `Y(X) = D`. -/
theorem unexploitable_iff : Unexploitable X ↔ ∀ Y, ¬(Cooperates X Y ∧ Defects Y X) := by
  simp only [Unexploitable, ← not_cooperates_iff_defects, not_and, not_not]

end outcomes

end AiAlignment.ModalCombat
