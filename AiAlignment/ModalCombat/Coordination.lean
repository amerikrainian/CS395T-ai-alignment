import AiAlignment.ModalCombat.Optimality

/-!
# The coordination game

In the coordination game each player picks action A or B, and both gain iff they pick the same.
It has two actions, so the modal agents are exactly those of the Prisoner's Dilemma, read
differently: "cooperate" (`play = true`) is A and "defect" (`play = false`) is B. Only the payoffs
change, and with them which outcomes count as good: here, matching.

## Leaders and followers

* `LeadA` (= FairBot): play A iff it is provable that the opponent plays A.
* `LeadB` (= `DiamondBot`): play B iff it is provable that the opponent plays B.
* `FollowA`: play A iff `PA + 1` proves the opponent plays A against AlwaysA (CooperateBot).
* `FollowB`: play B iff `PA + 1` proves the opponent plays B against AlwaysB (DefectBot).

Results (`leaders_and_followers`). Every agent trivially coordinates with itself (both sides of a
self-match are the same computation); the leaders do so on their own convention, and so do the
followers. A follower coordinates with both leaders, on the leader's convention, and with both
constant agents. Two leaders with different conventions miscoordinate, each yielding to the other's
convention (`LeadA_LeadB_swap`; compare orthonormal, *Modal Bargaining Agents*, 2015), and so do
two followers with different defaults (`FollowA_FollowB_swap`).
The `PA + 1` in the followers matters: with plain `PA`, `FollowA` miscoordinates with `LeadB`.

## No universal coordinator

`no_universal_coordinator`: for every modal agent `X` there is a modal agent it miscoordinates with
at every world from some point on. The witness is a truncated *contrarian* (after A. Mennen,
*Modal Combat for games other than the prisoner's dilemma*, 2017, Thm 1): `Contra N` plays at
world `n` the opposite of what the opponent played at world `n - 1`, for `n ≤ N`, and then keeps
playing the opposite of the opponent's move at world `N - 1`. The proof:

1. Against any fixed valuation, a fully modalized formula is eventually constant along the line,
   because each boxed subformula can only switch from true to false, once
   (`evalAt_eventually_const`; Mennen's sublemma).
2. The untruncated contrarian is not a modal agent, but `Contra N` agrees with it up to world
   `N`, for every `N` (`contra_agree`), so "`Z` against the contrarian" is a formula of `Z`
   evaluated at a fixed valuation, hence eventually constant (`zmove_stable`).
3. Take `N` past the point where every agent in `X`'s family has settled against the contrarian.
   Then `Contra N` agrees with the contrarian at every world (`contra_eq`), and the contrarian
   plays the opposite of `X`'s settled move.

The same witness shows that in the Prisoner's Dilemma reading every modal agent meets a modal
agent with an asymmetric outcome: one of the two exploits the other (`exists_exploit`).
-/

namespace AiAlignment.ModalCombat

open FFL.ProvabilityLogic Formula Agent

/-! ### Coordination -/

/-- `X` and `Y` coordinate: they play the same action at all sufficiently high worlds. -/
def Coordinates (X Y : Agent) : Prop := ∃ k, ∀ n ≥ k, play n X Y = play n Y X

/-- `X` and `Y` miscoordinate: they play different actions at all sufficiently high worlds. -/
def Miscoordinates (X Y : Agent) : Prop := ∃ k, ∀ n ≥ k, play n X Y ≠ play n Y X

lemma not_coordinates_of_miscoordinates {X Y : Agent} (h : Miscoordinates X Y) :
    ¬Coordinates X Y := fun ⟨k, hk⟩ ↦ by
  obtain ⟨l, hl⟩ := h
  exact hl (max k l) (le_max_right _ _) (hk _ (le_max_left _ _))

/-! ### Leaders and followers -/

/-- Leader for convention B: play B iff it is provable that the opponent plays B. This is
`DiamondBot` read as an agent of the coordination game. The leader for A is FairBot. -/
abbrev LeadB : Agent := DiamondBot

/-- Follower with default A: play A iff `PA + 1` proves the opponent plays A against AlwaysA. -/
def FollowA : Agent := probe CB 1 true

/-- Follower with default B: play B iff `PA + 1` proves the opponent plays B against AlwaysB. -/
def FollowB : Agent := mk 1 ![DB] (∼□(∼□^[1]⊥ 🡒 coopLit false)) fun _ ↦ ⟨trivial, trivial⟩

section matchups

variable {n : ℕ} {Y : Agent}

lemma play_FollowA : play n FollowA Y = true ↔ ∀ m < n, 1 ≤ m → play m Y CB = true :=
  play_probe

lemma play_FollowB : play n FollowB Y = false ↔ ∀ m < n, 1 ≤ m → play m Y DB = false := by
  rw [play_eq]
  change evalAt (fun (a : Option (Fin 1)) m ↦ play m Y (FollowB.target a)) n
    (∼□(∼□^[1]⊥ 🡒 coopLit false)) = false ↔ _
  rw [evalAt_neg, Bool.not_eq_false', evalAt_box]
  simp only [evalAt_imp, evalAt_neg, evalAt_boxItr_bot, evalAt_coopLit, Bool.not_not,
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact forall₂_congr fun m _ ↦ by rw [imp_iff_not_or, not_le]; rfl

/-- `LeadB` plays B against itself at every world. -/
theorem LeadB_self : DefectFrom 0 LeadB LeadB := by
  intro n _
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    exact Bool.eq_false_iff.mpr fun h ↦ by
      obtain ⟨m, hm, hm'⟩ := play_DiamondBot.mp h
      rw [ih m hm (Nat.zero_le _)] at hm'
      exact Bool.noConfusion hm'

/-- **Two leaders miscoordinate.** From world 1 on, `LeadA` plays B and `LeadB` plays A: each
yields to the other's convention. -/
theorem LeadA_LeadB_swap : DefectFrom 1 FB LeadB ∧ CoopFrom 1 LeadB FB := by
  have hB0 : play 0 LeadB FB = false :=
    Bool.eq_false_iff.mpr fun h ↦ by obtain ⟨m, hm, _⟩ := play_DiamondBot.mp h; omega
  refine ⟨fun n hn ↦ Bool.eq_false_iff.mpr fun h ↦ ?_, fun n hn ↦
    play_DiamondBot.mpr ⟨0, hn, play_FB.mpr fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩⟩
  rw [play_FB.mp h 0 hn] at hB0
  exact Bool.noConfusion hB0

/-- `FollowA` plays A against everyone that plays A against AlwaysA from world 1 on. -/
lemma FollowA_coop_of (h : ∀ m ≥ 1, play m Y CB = true) : CoopFrom 0 FollowA Y :=
  fun _ _ ↦ play_FollowA.mpr fun m _ hm ↦ h m hm

/-- `FollowB` plays B against everyone that plays B against AlwaysB from world 1 on. -/
lemma FollowB_defect_of (h : ∀ m ≥ 1, play m Y DB = false) : DefectFrom 0 FollowB Y :=
  fun _ _ ↦ play_FollowB.mpr fun m _ hm ↦ h m hm

lemma play_LeadB_CB (hn : 1 ≤ n) : play n LeadB CB = true :=
  play_DiamondBot.mpr ⟨0, hn, play_CB _ _⟩

lemma play_LeadB_DB : play n LeadB DB = false :=
  Bool.eq_false_iff.mpr fun h ↦ by
    obtain ⟨m, _, hm⟩ := play_DiamondBot.mp h
    rw [play_DB] at hm
    exact Bool.noConfusion hm

/-- `FollowA` coordinates on A with `LeadA` (provably in `PA`). -/
theorem FollowA_LeadA : CoopFrom 0 FollowA FB ∧ CoopFrom 0 FB FollowA := by
  have h := FollowA_coop_of fun m _ ↦ FB_coop_CB m (Nat.zero_le _)
  exact ⟨h, fun n _ ↦ play_FB.mpr fun m _ ↦ h m (Nat.zero_le _)⟩

/-- `FollowA` coordinates on A with `LeadB` (provably in `PA + 1`): `LeadB` gives in. -/
theorem FollowA_LeadB : CoopFrom 0 FollowA LeadB ∧ CoopFrom 1 LeadB FollowA := by
  have h := FollowA_coop_of fun m hm ↦ play_LeadB_CB hm
  exact ⟨h, fun n hn ↦ play_DiamondBot.mpr ⟨0, hn, h 0 le_rfl⟩⟩

/-- `FollowB` coordinates on B with `LeadA` (provably in `PA + 1`): `LeadA` gives in. -/
theorem FollowB_LeadA : DefectFrom 0 FollowB FB ∧ DefectFrom 1 FB FollowB := by
  have h := FollowB_defect_of fun m hm ↦ FB_defect_DB m hm
  exact ⟨h, fun n hn ↦ Bool.eq_false_iff.mpr fun hc ↦
    Bool.noConfusion ((h 0 le_rfl).symm.trans (play_FB.mp hc 0 hn))⟩

/-- `FollowB` coordinates on B with `LeadB` (provably in `PA`). -/
theorem FollowB_LeadB : DefectFrom 0 FollowB LeadB ∧ DefectFrom 0 LeadB FollowB := by
  have h := FollowB_defect_of fun m _ ↦ play_LeadB_DB (n := m)
  refine ⟨h, fun n _ ↦ Bool.eq_false_iff.mpr fun hc ↦ ?_⟩
  obtain ⟨m, _, hm⟩ := play_DiamondBot.mp hc
  rw [h m (Nat.zero_le _)] at hm
  exact Bool.noConfusion hm

/-- `FollowA` matches AlwaysA (provably in `PA`) and AlwaysB (provably in `PA + 2`). -/
theorem FollowA_constant : CoopFrom 0 FollowA CB ∧ DefectFrom 2 FollowA DB :=
  ⟨FollowA_coop_of fun _ _ ↦ play_CB _ _, fun n hn ↦ Bool.eq_false_iff.mpr fun hc ↦ by
    have := play_FollowA.mp hc 1 (by omega) le_rfl
    rw [play_DB] at this
    exact Bool.noConfusion this⟩

/-- `FollowB` matches AlwaysB (provably in `PA`) and AlwaysA (provably in `PA + 2`). -/
theorem FollowB_constant : DefectFrom 0 FollowB DB ∧ CoopFrom 2 FollowB CB :=
  ⟨FollowB_defect_of fun _ _ ↦ play_DB _ _, fun n hn ↦ by
    by_contra hc
    have := play_FollowB.mp (Bool.eq_false_iff.mpr hc) 1 (by omega) le_rfl
    rw [play_CB] at this
    exact Bool.noConfusion this⟩

/-- Each follower coordinates with itself (provably in `PA`). -/
theorem followers_self : CoopFrom 0 FollowA FollowA ∧ DefectFrom 0 FollowB FollowB :=
  ⟨FollowA_coop_of fun m _ ↦ FollowA_constant.1 m (Nat.zero_le _),
    FollowB_defect_of fun m _ ↦ FollowB_constant.1 m (Nat.zero_le _)⟩

/-- **Two followers miscoordinate.** From world 2 on, `FollowA` plays B and `FollowB` plays A. -/
theorem FollowA_FollowB_swap : DefectFrom 2 FollowA FollowB ∧ CoopFrom 2 FollowB FollowA := by
  have hB1 : play 1 FollowB CB = false :=
    play_FollowB.mpr fun m hm hm' ↦ absurd hm (by omega)
  have hA1 : play 1 FollowA DB = true :=
    play_FollowA.mpr fun m hm hm' ↦ absurd hm (by omega)
  refine ⟨fun n hn ↦ Bool.eq_false_iff.mpr fun hc ↦ ?_, fun n hn ↦ ?_⟩
  · rw [play_FollowA.mp hc 1 (by omega) le_rfl] at hB1
    exact Bool.noConfusion hB1
  · by_contra hc
    rw [play_FollowB.mp (Bool.eq_false_iff.mpr hc) 1 (by omega) le_rfl] at hA1
    exact Bool.noConfusion hA1

/-- **Leaders and followers in the coordination game** (paper, §7, open problem 3). A follower
coordinates with both leaders, while two leaders with different conventions, or two followers
with different defaults, miscoordinate. -/
theorem leaders_and_followers :
    Coordinates FollowA FB ∧ Coordinates FollowA LeadB ∧
    Coordinates FollowB FB ∧ Coordinates FollowB LeadB ∧
    Miscoordinates FB LeadB ∧ Miscoordinates FollowA FollowB := by
  refine ⟨⟨1, fun n hn ↦ ?_⟩, ⟨1, fun n hn ↦ ?_⟩,
    ⟨1, fun n hn ↦ ?_⟩, ⟨1, fun n hn ↦ ?_⟩, ⟨1, fun n hn ↦ ?_⟩, ⟨2, fun n hn ↦ ?_⟩⟩
  · rw [FollowA_LeadA.1 n (by omega), FollowA_LeadA.2 n (by omega)]
  · rw [FollowA_LeadB.1 n (by omega), FollowA_LeadB.2 n hn]
  · rw [FollowB_LeadA.1 n (by omega), FollowB_LeadA.2 n hn]
  · rw [FollowB_LeadB.1 n (by omega), FollowB_LeadB.2 n (by omega)]
  · rw [LeadA_LeadB_swap.1 n hn, LeadA_LeadB_swap.2 n hn]; decide
  · rw [FollowA_FollowB_swap.1 n hn, FollowA_FollowB_swap.2 n hn]; decide

end matchups

/-! ### Eventual constancy against any valuation -/

/-- **Mennen's sublemma.** Against any valuation whatsoever, a fully modalized formula is
eventually constant along the line: each boxed subformula switches from true to false at most
once. -/
lemma evalAt_eventually_const {α : Type*} {v : α → ℕ → Bool} {A : Formula α}
    (hA : A.Modalized) : ∃ N, ∀ n ≥ N, evalAt v n A = evalAt v N A := by
  induction A with
  | atom a => exact absurd rfl (hA a)
  | falsum => exact ⟨0, fun _ _ ↦ rfl⟩
  | imp A B ihA ihB =>
    obtain ⟨NA, hNA⟩ := ihA fun a ↦ (hA a).1
    obtain ⟨NB, hNB⟩ := ihB fun a ↦ (hA a).2
    refine ⟨max NA NB, fun n hn ↦ ?_⟩
    rw [evalAt_imp, evalAt_imp, hNA n (le_of_max_le_left hn), hNB n (le_of_max_le_right hn),
      hNA _ (le_max_left _ _), hNB _ (le_max_right _ _)]
  | box B _ =>
    by_cases h : ∀ m, evalAt v m B = true
    · exact ⟨0, fun n _ ↦ by
        rw [show evalAt v n (□B) = true from evalAt_box.mpr fun m _ ↦ h m,
          show evalAt v 0 (□B) = true from evalAt_box.mpr fun m _ ↦ h m]⟩
    · obtain ⟨m, hm⟩ := not_forall.mp h
      have hf (n : ℕ) (hn : m + 1 ≤ n) : evalAt v n (□B) = false :=
        Bool.eq_false_iff.mpr fun hc ↦ hm (evalAt_box.mp hc m (by omega))
      exact ⟨m + 1, fun n hn ↦ by rw [hf n hn, hf _ le_rfl]⟩

/-! ### The contrarian -/

section contrarian

variable {α : Type*} {v : α → ℕ → Bool} {n j : ℕ}

/-- "This world is world `j`". -/
def worldEq (j : ℕ) : Formula α := □^[j + 1]⊥ ⋏ ∼□^[j]⊥

/-- "Atom `a` held at world `j`" (and `j` lies below this world). -/
def heldAt (a : α) (j : ℕ) : Formula α := ∼□(worldEq j 🡒 ∼#a)

/-- The contrarian formula, truncated at `N`: at world `n ≥ 1`, "`a` did not hold at world
`min n N - 1`"; true at world `0`. -/
def contraφ (a : α) : ℕ → Formula α
  | 0 => □⊥ ⋎ ∼heldAt a 0
  | N + 1 => (□^[N + 1]⊥ ⋏ contraφ a N) ⋎ (∼□^[N + 1]⊥ ⋏ ∼heldAt a N)

lemma evalAt_worldEq : evalAt v n (worldEq j) = decide (n = j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [worldEq, evalAt_and, evalAt_neg, evalAt_boxItr_bot, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

lemma evalAt_heldAt {a : α} : evalAt v n (heldAt a j) = (decide (j < n) && v a j) := by
  apply Bool.eq_iff_iff.mpr
  rw [heldAt, evalAt_neg, Bool.not_eq_true', ← Bool.not_eq_true, evalAt_box]
  simp only [evalAt_imp, evalAt_worldEq, evalAt_neg, evalAt_atom, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h
    by_contra! H
    exact h fun m hm ↦ by
      by_cases hmj : m = j
      · subst hmj; exact .inr (Bool.eq_false_iff.mpr (H hm))
      · exact .inl hmj
  · rintro ⟨hj, hv⟩ h
    rcases h j hj with h | h
    · exact h rfl
    · rw [hv] at h; exact Bool.noConfusion h

lemma evalAt_contraφ {a : α} (N : ℕ) :
    evalAt v n (contraφ a N) = (n == 0 || !v a (min n N - 1)) := by
  induction N with
  | zero =>
    rcases n with _ | n <;> simp [contraφ, evalAt_heldAt]
  | succ N ih =>
    simp only [contraφ, evalAt_or, evalAt_and, evalAt_boxItr_bot, ih, evalAt_neg, evalAt_heldAt]
    by_cases h : n < N + 1
    · rw [min_eq_left (by omega : n ≤ N), min_eq_left (by omega : n ≤ N + 1)]
      simp [h]
    · rw [min_eq_right (by omega : N + 1 ≤ n)]
      rcases n with _ | n
      · omega
      · simp [h, show N < n + 1 by omega]

lemma contraφ_modalized {a : α} (N : ℕ) : (contraφ a N).Modalized := by
  intro p
  induction N with
  | zero => simp [contraφ, heldAt, ModalizedIn]
  | succ N ih => simp [contraφ, heldAt, ModalizedIn, ih]

end contrarian

/-- The contrarian truncated at `N`: at world `n ≥ 1` it plays the opposite of what its opponent
played against it at world `min n N - 1`; at world `0` it plays A. -/
def Contra (N : ℕ) : Agent := mk 0 Fin.elim0 (contraφ none N) (contraφ_modalized N)

lemma play_Contra (n N : ℕ) (Z : Agent) :
    play n (Contra N) Z = (n == 0 || !play (min n N - 1) Z (Contra N)) := by
  rw [play_eq]
  change evalAt (fun (a : Option (Fin 0)) m ↦ play m Z ((Contra N).target a)) n
    (contraφ none N) = _
  rw [evalAt_contraφ]
  rfl

/-- Contrarians truncated at different points agree below both truncation points, as do all
agents' moves against them. -/
lemma contra_agree : ∀ m N N', m < N → m < N' → ∀ Z : Agent,
    play m (Contra N) Z = play m (Contra N') Z ∧ play m Z (Contra N) = play m Z (Contra N') := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro N N' hN hN' Z
    refine ⟨?_, ?_⟩
    · rw [play_Contra, play_Contra, min_eq_left hN.le, min_eq_left hN'.le]
      rcases m with _ | m
      · rfl
      · rw [Nat.add_sub_cancel, (ih m (by omega) N N' (by omega) (by omega) Z).2]
    · rw [play_eq m Z (Contra N), play_eq m Z (Contra N')]
      exact evalAt_congr_of_modalized Z.modalized fun a l hl ↦
        (ih l hl N N' (by omega) (by omega) _).1

/-- The (untruncated) contrarian's move against `Z` at world `m`. -/
def cmove (Z : Agent) (m : ℕ) : Bool := play m (Contra (m + 1)) Z

/-- `Z`'s move against the (untruncated) contrarian at world `m`. -/
def zmove (Z : Agent) (m : ℕ) : Bool := play m Z (Contra (m + 1))

lemma zmove_eq (Z : Agent) (n : ℕ) :
    zmove Z n = evalAt (fun a l ↦ cmove (Z.target a) l) n Z.φ := by
  rw [zmove, play_eq]
  exact evalAt_congr_of_modalized Z.modalized fun a l hl ↦
    (contra_agree l (n + 1) (l + 1) (by omega) (by omega) _).1

lemma cmove_zero (Z : Agent) : cmove Z 0 = true := by
  rw [cmove, play_Contra]; rfl

lemma cmove_succ (Z : Agent) (m : ℕ) : cmove Z (m + 1) = !zmove Z m := by
  rw [cmove, play_Contra, min_eq_left (by omega), Nat.add_sub_cancel, zmove,
    (contra_agree m (m + 1 + 1) (m + 1) (by omega) (by omega) Z).2]
  rfl

/-- Every agent eventually settles against the contrarian. -/
lemma zmove_stable (Z : Agent) : ∃ M, ∀ n ≥ M, zmove Z n = zmove Z M := by
  obtain ⟨M, hM⟩ := evalAt_eventually_const (v := fun a l ↦ cmove (Z.target a) l) Z.modalized
  exact ⟨M, fun n hn ↦ by rw [zmove_eq, zmove_eq, hM n hn]⟩

/-- Once every agent of `X`'s family has settled against the contrarian by world `N - 1`,
`Contra N` plays like the contrarian against all of them, at every world. -/
lemma contra_eq (X : Agent) {N : ℕ} (hN : 1 ≤ N)
    (hstab : ∀ Z ∈ X.family, ∀ n ≥ N - 1, zmove Z n = zmove Z (N - 1)) :
    ∀ m, ∀ Z ∈ X.family, play m (Contra N) Z = cmove Z m ∧ play m Z (Contra N) = zmove Z m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Z hZ
    refine ⟨?_, ?_⟩
    · rcases m with _ | m
      · rw [cmove_zero, play_Contra]; rfl
      · rw [cmove_succ, play_Contra, (ih (min (m + 1) N - 1) (by omega) Z hZ).2,
          show (m + 1 == 0) = false from rfl, Bool.false_or]
        congr 1
        by_cases h : m + 1 ≤ N
        · rw [min_eq_left h, Nat.add_sub_cancel]
        · rw [min_eq_right (by omega), hstab Z hZ m (by omega)]
    · rw [play_eq, zmove_eq]
      exact evalAt_congr_of_modalized Z.modalized fun a l hl ↦
        (ih l hl _ (target_mem_family hZ a)).1

private lemma le_sum_of_mem' {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

/-- **No universal coordinator** (paper, §7, open problem 3). For every modal agent `X` there is
a modal agent `Y` that it miscoordinates with: from some world on, they play different actions. -/
theorem no_universal_coordinator (X : Agent) : ∃ Y, Miscoordinates X Y := by
  choose M hM using zmove_stable
  set N := (X.family.map M).sum + 1 with hNdef
  have hstab : ∀ Z ∈ X.family, ∀ n ≥ N - 1, zmove Z n = zmove Z (N - 1) := fun Z hZ n hn ↦ by
    have : M Z ≤ N - 1 := by
      rw [hNdef, Nat.add_sub_cancel]
      exact le_sum_of_mem' (List.mem_map_of_mem hZ)
    rw [hM Z n (by omega), hM Z (N - 1) this]
  refine ⟨Contra N, N, fun n hn ↦ ?_⟩
  have hX := mem_family_self X
  obtain ⟨h₁, h₂⟩ := contra_eq X (by omega) hstab n X hX
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rw [h₁, h₂, cmove_succ, hstab X hX n (by omega), hstab X hX (n + 1) (by omega)]
  cases zmove X (N - 1) <;> decide

/-- No modal agent coordinates with every modal agent. -/
theorem not_exists_universal_coordinator : ¬∃ X, ∀ Y, Coordinates X Y := fun ⟨X, hX⟩ ↦ by
  obtain ⟨Y, hY⟩ := no_universal_coordinator X
  exact not_coordinates_of_miscoordinates hY (hX Y)

/-- In the Prisoner's Dilemma reading: every modal agent meets a modal agent with an asymmetric
outcome, one of the two exploiting the other. -/
theorem exists_exploit (X : Agent) :
    ∃ Y, (Cooperates X Y ∧ Defects Y X) ∨ (Defects X Y ∧ Cooperates Y X) := by
  obtain ⟨Y, k, hk⟩ := no_universal_coordinator X
  refine ⟨Y, ?_⟩
  rcases cooperates_or_defects X Y with ⟨l, hl⟩ | ⟨l, hl⟩
  · refine .inl ⟨⟨l, hl⟩, max k l, fun n hn ↦ Bool.eq_false_iff.mpr fun h ↦ ?_⟩
    exact hk n (le_of_max_le_left hn) ((hl n (le_of_max_le_right hn)).trans h.symm)
  · refine .inr ⟨⟨l, hl⟩, max k l, fun n hn ↦ ?_⟩
    have := hk n (le_of_max_le_left hn)
    rw [hl n (le_of_max_le_right hn)] at this
    exact (Bool.not_eq_false _).mp (Ne.symm this)

end AiAlignment.ModalCombat
