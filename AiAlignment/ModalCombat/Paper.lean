import AiAlignment.ModalCombat.Bots

/-!
# Results of Barasz et al. (arXiv:1401.5577), modal part

Theorem numbers refer to the paper.
-/

namespace AiAlignment.ModalCombat

open FFL.ProvabilityLogic Formula Agent

variable {n : ℕ} {X : Agent}

/-! ### How the standard agents play -/

@[simp] lemma play_CB (n : ℕ) (X : Agent) : play n CB X = true := by
  rw [play_eq]; rfl

@[simp] lemma play_DB (n : ℕ) (X : Agent) : play n DB X = false := by
  rw [play_eq]; rfl

lemma play_FB : play n FB X = true ↔ ∀ m < n, play m X FB = true := by
  rw [play_eq]; simp

lemma play_PB : play n PB X = true ↔
    (∀ m < n, play m X PB = true) ∧ ∀ m < n, 0 < m → play m X DB = false := by
  rw [play_eq]
  simp only [PB_φ, evalAt_and, evalAt_box, evalAt_atom, PB_target_none, evalAt_imp,
    evalAt_neg, evalAt_box_bot, PB_target_some, Bool.and_eq_true, Bool.not_not,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  exact and_congr_right fun _ ↦ forall₂_congr fun m _ ↦ by
    rcases m with _ | m <;> simp

/-! ### FairBot (Theorem 3.1) -/

/-- **Theorem 3.1.** `PA ⊢ [FB(FB) = C]`. -/
theorem FB_coop_FB : CoopFrom 0 FB FB := by
  intro n _
  induction n using Nat.strong_induction_on with
  | _ n ih => exact play_FB.mpr fun m hm ↦ ih m hm (Nat.zero_le _)

theorem FB_coop_CB : CoopFrom 0 FB CB := fun _ _ ↦ play_FB.mpr fun _ _ ↦ play_CB _ _

/-- `PA + 1 ⊢ [FB(DB) = D]`. -/
theorem FB_defect_DB : DefectFrom 1 FB DB := fun n hn ↦
  Bool.eq_false_iff.mpr fun h ↦ by simpa using play_FB.mp h 0 hn

/-- …but `PA ⊬ [FB(DB) = D]` (paper, §2: `PA ⊬ ¬□[DB(X) = C]`). -/
theorem not_FB_defect_DB_zero : ¬DefectFrom 0 FB DB := fun h ↦
  absurd (h 0 le_rfl) (by decide)

/-- FairBot is unexploitable: whenever it cooperates, its opponent provably cooperates back. -/
theorem FB_coop_imp {Y : Agent} (h : Cooperates FB Y) : CoopFrom 0 Y FB := by
  obtain ⟨k, hk⟩ := h
  intro m _
  exact play_FB.mp (hk (max k (m + 1)) (le_max_left _ _)) m (by omega)

theorem FB_unexploitable : Unexploitable FB := fun _ h ↦ ⟨0, FB_coop_imp h⟩

/-! ### PrudentBot (Theorem 3.2) -/

/-- `PA + 1 ⊢ [PB(DB) = D]`. -/
theorem PB_defect_DB : DefectFrom 1 PB DB := fun n hn ↦
  Bool.eq_false_iff.mpr fun h ↦ by simpa using (play_PB.mp h).1 0 hn

/-- `PA + 2 ⊢ [PB(CB) = D]`. -/
theorem PB_defect_CB : DefectFrom 2 PB CB := fun n hn ↦
  Bool.eq_false_iff.mpr fun h ↦ by simpa using (play_PB.mp h).2 1 hn Nat.one_pos

/-- …but `PA + 1 ⊬ [PB(CB) = D]`. -/
theorem not_PB_defect_CB_one : ¬DefectFrom 1 PB CB := fun h ↦ by
  have := h 1 le_rfl
  rw [play_PB.mpr ⟨fun _ _ ↦ play_CB _ _, fun m hm hm' ↦ by omega⟩] at this
  exact Bool.noConfusion this

theorem PB_coop_PB : CoopFrom 0 PB PB := by
  intro n _
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    exact play_PB.mpr ⟨fun m hm ↦ ih m hm (Nat.zero_le _), fun m _ hm ↦ PB_defect_DB m hm⟩

theorem PB_FB_coop : CoopFrom 0 PB FB ∧ CoopFrom 0 FB PB := by
  suffices ∀ n, play n PB FB = true ∧ play n FB PB = true from
    ⟨fun n _ ↦ (this n).1, fun n _ ↦ (this n).2⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    exact ⟨play_PB.mpr ⟨fun m hm ↦ (ih m hm).2, fun m _ hm ↦ FB_defect_DB m hm⟩,
      play_FB.mpr fun m hm ↦ (ih m hm).1⟩

/-- PrudentBot is unexploitable: whenever it cooperates, its opponent provably cooperates back. -/
theorem PB_coop_imp {Y : Agent} (h : Cooperates PB Y) : CoopFrom 0 Y PB := by
  obtain ⟨k, hk⟩ := h
  intro m _
  exact (play_PB.mp (hk (max k (m + 1)) (le_max_left _ _))).1 m (by omega)

theorem PB_unexploitable : Unexploitable PB := fun _ h ↦ ⟨0, PB_coop_imp h⟩

/-- Theorem 3.2. PrudentBot is unexploitable, cooperates with itself and with FairBot, and
defects against CooperateBot. -/
theorem theorem_3_2 :
    Unexploitable PB ∧ CoopFrom 0 PB PB ∧ CoopFrom 0 PB FB ∧ CoopFrom 0 FB PB ∧
      DefectFrom 2 PB CB :=
  ⟨PB_unexploitable, PB_coop_PB, PB_FB_coop.1, PB_FB_coop.2, PB_defect_CB⟩

/-! ### Theorem 4.10 -/

/-- Theorem 4.10. A rank-0 modal agent that provably cooperates with FairBot also provably
cooperates with CooperateBot. So no rank-0 agent achieves what PrudentBot (rank 1) does. -/
theorem theorem_4_10 (hX : X.arity = 0) (h : CoopFrom 0 X FB) : CoopFrom 0 X CB := by
  intro n _
  rw [play_eq, ← h n (Nat.zero_le _), play_eq]
  refine evalAt_congr fun a m _ ↦ ?_
  obtain _ | i := a
  · rw [play_CB, target, play_FB.mpr fun l _ ↦ h l (Nat.zero_le _)]
  · exact (Fin.elim0 (hX ▸ i))

end AiAlignment.ModalCombat
