import AiAlignment.ModalCombat.Equilibrium

/-!
# Obstacles to optimality

* **Separation.** "For any modal agents X and Y, either their outputs are identical on all modal
  agents, or there exists a modal agent Z which cooperates against X but defects against Y."
  The paper gives TrollBot as an "enlightening example" but no proof. `separation` proves it,
  with `Z` a probe "cooperate iff `PA + k` proves the opponent plays `b` against `W`". As a
  corollary (`no_dominant_agent`), no modal agent does at least as well as every other modal agent
  against every modal opponent.
* **JustBot.** JustBot plays exactly as FairBot does, and every modal agent treats the two alike
  (`JustBot_play`, `play_JustBot`).
* **WaitFairBot** "Any modal agent which defects against DefectBot will fail to
  achieve mutual cooperation with `WaitFairBot_K` for all sufficiently large `K`." The paper omits
  the proof and sketches it in footnote 9.
  `footnote_9` proves the claim, for every `K ≥ stabBound X DB`. The sketch's final step,
  "`X(WFB_K) = D`", is false as a statement about the outcome: `DiamondBot` defects against
  DefectBot and still ends up cooperating with every `WaitFairBot_K` (and is exploited by it,
  `DiamondBot_vs_WaitFB`). What is true, and what the claim needs, is that `X` defects against
  `WaitFairBot_K` at world `K`; `WaitFairBot_K` then defects against `X` from world `K + 1` on.
-/

namespace AiAlignment.ModalCombat

open FFL.ProvabilityLogic Formula Agent

/-! ### Separation -/

/-- The literal "the opponent plays `b` against sub-agent `0`": cooperation if `b`, defection
otherwise. -/
def coopLit (b : Bool) : Formula (Option (Fin 1)) := if b then sub 0 else ∼sub 0

/-- `probe W k b` cooperates with an opponent iff `PA + k` proves that the opponent plays `b`
(`true` = cooperate) against `W`. TrollBot is `probe DB 0 true`. -/
def probe (W : Agent) (k : ℕ) (b : Bool) : Agent :=
  mk 1 ![W] (□(∼□^[k]⊥ 🡒 coopLit b)) fun _ ↦ trivial

lemma evalAt_coopLit {v : Option (Fin 1) → ℕ → Bool} {m : ℕ} {b : Bool} :
    evalAt v m (coopLit b) = (v (some 0) m == b) := by
  cases b
  · change (!v (some 0) m || false) = _
    cases v (some 0) m <;> rfl
  · change v (some 0) m = _
    cases v (some 0) m <;> rfl

lemma play_probe {W Z : Agent} {k n : ℕ} {b : Bool} :
    play n (probe W k b) Z = true ↔ ∀ m < n, k ≤ m → play m Z W = b := by
  rw [play_eq]
  -- restate over `Option (Fin 1)`: simp lemmas do not see through `Fin (probe W k b).arity`
  change evalAt (fun (a : Option (Fin 1)) m ↦ play m Z ((probe W k b).target a)) n
    (□(∼□^[k]⊥ 🡒 coopLit b)) = true ↔ _
  simp only [evalAt_box, evalAt_imp, evalAt_neg, evalAt_boxItr_bot, evalAt_coopLit,
    Bool.not_not, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact forall₂_congr fun m _ ↦ by rw [imp_iff_not_or, not_le]; rfl

/-- `X` and `Y` behave identically against every modal agent (in the sense of the outcome
actually reached). -/
def BehavEquiv (X Y : Agent) : Prop := ∀ W, Cooperates X W ↔ Cooperates Y W

/-- **Separation.** Two modal agents that do not behave identically against all modal
agents are told apart by some modal agent: it cooperates with `Y` and defects against `X`. -/
theorem separation {X Y : Agent} (h : ¬BehavEquiv X Y) :
    ∃ Z, Cooperates Z Y ∧ Defects Z X := by
  obtain ⟨W, hW⟩ := not_forall.mp h
  -- `Y` plays `b` against `W` and `X` plays `!b`, both from world `k` on.
  obtain ⟨b, hY, hX⟩ : ∃ b : Bool, (∀ m ≥ max (stabBound X W) (stabBound Y W), play m Y W = b) ∧
      ∀ m ≥ max (stabBound X W) (stabBound Y W), play m X W = !b := by
    rcases cooperates_or_defects X W with hX | hX
    · have hY : Defects Y W := not_cooperates_iff_defects.mp fun hY ↦ hW (iff_of_true hX hY)
      exact ⟨false, fun m hm ↦ defects_iff_defectFrom.mp hY m (le_of_max_le_right hm),
        fun m hm ↦ cooperates_iff_coopFrom.mp hX m (le_of_max_le_left hm)⟩
    · have hY : Cooperates Y W := not_defects_iff_cooperates.mp fun hY ↦
        hW (iff_of_false (not_cooperates_of_defects hX) (not_cooperates_of_defects hY))
      exact ⟨true, fun m hm ↦ cooperates_iff_coopFrom.mp hY m (le_of_max_le_right hm),
        fun m hm ↦ defects_iff_defectFrom.mp hX m (le_of_max_le_left hm)⟩
  set k := max (stabBound X W) (stabBound Y W)
  refine ⟨probe W k b, ⟨0, fun n _ ↦ play_probe.mpr fun m _ hm ↦ hY m hm⟩,
    ⟨k + 1, fun n hn ↦ Bool.eq_false_iff.mpr fun hc ↦ ?_⟩⟩
  have := play_probe.mp hc k (by omega) le_rfl
  rw [hX k le_rfl] at this
  cases b <;> simp at this

/-- CooperateBot and DefectBot behave differently (against anyone). -/
lemma not_behavEquiv_CB_DB : ¬BehavEquiv CB DB := fun h ↦
  not_cooperates_of_defects ⟨0, fun _ _ ↦ play_DB _ _⟩ ((h CB).mp ⟨0, fun _ _ ↦ play_CB _ _⟩)

/-- **No dominant modal agent.** For any Prisoner's Dilemma payoffs and any modal agent
`X`, some modal agent `Y` does strictly better than `X` against some modal opponent `Z`. So
"optimal" cannot mean "at least as good as every agent against every opponent". -/
theorem no_dominant_agent {α : Type*} [LinearOrder α] (g : PDPayoffs α) (X : Agent) :
    ∃ Y Z, payoff g X Z < payoff g Y Z := by
  obtain ⟨Y, hY⟩ : ∃ Y, ¬BehavEquiv Y X := by
    by_contra! H
    exact not_behavEquiv_CB_DB fun W ↦ (H CB W).trans (H DB W).symm
  obtain ⟨Z, hZY, hZX⟩ := separation (X := X) (Y := Y) fun h ↦ hY fun W ↦ (h W).symm
  refine ⟨Y, Z, ?_⟩
  have hSR := g.hPS.trans g.hRP
  have hPT := g.hRP.trans g.hTR
  have hST := hSR.trans g.hTR
  have := g.hRP; have := g.hTR
  have hZX' := not_cooperates_of_defects hZX
  unfold payoff
  by_cases h₁ : Cooperates X Z <;> by_cases h₂ : Cooperates Y Z <;>
    simp only [h₁, h₂, hZX', hZY, ↓reduceIte] <;> assumption

/-! ### JustBot -/

/-- JustBot plays exactly as FairBot does, at every world and against every opponent. -/
theorem JustBot_play (n : ℕ) (Y : Agent) : play n JustBot Y = play n FB Y := by
  rw [play_eq n JustBot Y, play_eq n FB Y]
  rfl

/-- Every modal agent treats JustBot as it treats FairBot, at every world (via
Thm 4.8: JustBot is exploitable only by non-modal agents). -/
theorem play_JustBot (n : ℕ) (Y : Agent) : play n Y JustBot = play n Y FB := by
  rw [play_eq n Y JustBot, play_eq n Y FB]
  exact evalAt_congr fun _ _ _ ↦ JustBot_play _ _

/-! ### WaitFairBot -/

variable {K n : ℕ} {X Z : Agent}

lemma play_WaitFB : play n (WaitFB K) Z = true ↔
    K ≤ n ∧ ∀ m < n, K ≤ m → play m Z (WaitFB K) = true := by
  rw [play_eq]
  simp [imp_iff_not_or, not_lt]

/-- Below world `K`, `WaitFairBot_K` defects against everyone. -/
lemma play_WaitFB_of_lt (h : n < K) : play n (WaitFB K) Z = false :=
  Bool.eq_false_iff.mpr fun hc ↦ by have := (play_WaitFB.mp hc).1; omega

/-- At world `K`, `WaitFairBot_K` cooperates with everyone. -/
lemma play_WaitFB_self : play K (WaitFB K) Z = true :=
  play_WaitFB.mpr ⟨le_rfl, fun _ hm hm' ↦ absurd hm (not_lt.mpr hm')⟩

/-- Up to world `K`, every agent plays `WaitFairBot_K` as it plays DefectBot. -/
lemma play_vs_WaitFB_of_le (h : n ≤ K) : play n Z (WaitFB K) = play n Z DB := by
  rw [play_eq n Z (WaitFB K), play_eq n Z DB]
  exact evalAt_congr_of_modalized Z.modalized fun a m hm ↦ by
    rw [play_WaitFB_of_lt (by omega), play_DB]

/-- If `X` defects against `WaitFairBot_K` at world `K`, then `PA + (K + 1)` proves that
`WaitFairBot_K` defects against `X`. -/
lemma waitFB_defectFrom_of_play (h : play K X (WaitFB K) = false) :
    DefectFrom (K + 1) (WaitFB K) X := fun m hm ↦ Bool.eq_false_iff.mpr fun hc ↦ by
  have := (play_WaitFB.mp hc).2 K (by omega) le_rfl
  rw [h] at this
  exact Bool.noConfusion this

/-- A modal agent `X` that defects against DefectBot fails to reach
mutual cooperation with `WaitFairBot_K` for every `K ≥ stabBound X DB`: it defects against
`WaitFairBot_K` at world `K`, so `PA + (K + 1)` proves that `WaitFairBot_K` defects against `X`. -/
theorem footnote_9 (h : Defects X DB) (hK : stabBound X DB ≤ K) :
    play K X (WaitFB K) = false ∧ DefectFrom (K + 1) (WaitFB K) X := by
  have hXK : play K X (WaitFB K) = false := by
    rw [play_vs_WaitFB_of_le le_rfl]
    exact defects_iff_defectFrom.mp h K hK
  exact ⟨hXK, waitFB_defectFrom_of_play hXK⟩

/-- An agent that defects against DefectBot does not achieve
mutual cooperation with `WaitFairBot_K` for all sufficiently large `K`. -/
theorem not_mutual_coop_WaitFB (h : Defects X DB) :
    ∃ N, ∀ K ≥ N, ¬(Cooperates X (WaitFB K) ∧ Cooperates (WaitFB K) X) :=
  ⟨stabBound X DB, fun _ hK hc ↦
    not_cooperates_of_defects ⟨_, (footnote_9 h hK).2⟩ hc.2⟩

lemma play_DiamondBot : play n DiamondBot Z = true ↔ ∃ m < n, play m Z DiamondBot = true := by
  rw [play_eq, DiamondBot_φ, evalAt_neg, Bool.not_eq_true', ← Bool.not_eq_true, evalAt_box]
  simp

/-- The last step of footnote 9 seems to fail. DiamondBot ("cooperate iff it is consistent that the
opponent cooperates") defects against DefectBot, yet for every `K` it cooperates with
`WaitFairBot_K` from world `K + 1` on, while `WaitFairBot_K` defects against it. So "`X(WFB_K) = D`"
does not follow. -/
theorem DiamondBot_vs_WaitFB :
    DefectFrom 0 DiamondBot DB ∧
      ∀ K, CoopFrom (K + 1) DiamondBot (WaitFB K) ∧ DefectFrom (K + 1) (WaitFB K) DiamondBot := by
  refine ⟨fun m _ ↦ Bool.eq_false_iff.mpr fun hc ↦ ?_, fun K ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
  · obtain ⟨l, _, hl⟩ := play_DiamondBot.mp hc
    simp at hl
  · exact play_DiamondBot.mpr ⟨K, by omega, play_WaitFB_self⟩
  · refine waitFB_defectFrom_of_play (Bool.eq_false_iff.mpr fun hc ↦ ?_)
    obtain ⟨l, hl, hl'⟩ := play_DiamondBot.mp hc
    rw [play_WaitFB_of_lt hl] at hl'
    exact Bool.noConfusion hl'

end AiAlignment.ModalCombat
