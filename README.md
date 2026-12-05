# Formalizing Modal Combat

A Lean 4 formalization of Barasz, Christiano, Fallenstein, Herreshoff, LaVictoire, Yudkowsky,
[*Robust Cooperation in the Prisoner's Dilemma: Program Equilibrium via Provability
Logic*](https://arxiv.org/abs/1401.5577) (2014), built on
[Foundation](https://github.com/FormalizedFormalLogic/Foundation)'s provability logic GL and on
Mathlib.

Modal agents form an inductive type. A match-up is computed by recursion along the linear Kripke
model of GL, so the kernel settles concrete match-ups by `decide`.

## Contents (`AiAlignment/ModalCombat/`)

| File | Contents |
| --- | --- |
| `Agent.lean` | Modal agents, evaluation on the line, `play`, the readings `CoopFrom`, `Cooperates`, `Unexploitable` |
| `Bots.lean` | CooperateBot, DefectBot, FairBot, PrudentBot, TrollBot, JustBot, DiamondBot, WaitFairBot |
| `Kripke.lean` | `forces_iff_play`: `play` agrees with forcing in every finite GL model of the combat equations |
| `Paper.lean` | Thm 3.1 (`FB_coop_FB`), Thm 3.2 (`theorem_3_2`), Thm 4.10 (`theorem_4_10`), unexploitability of FairBot and PrudentBot |
| `Stabilization.lean` | Every outcome is constant from an explicit world `stabBound X Y`, so outcomes are decidable |
| `Equilibrium.lean` | Prisoner's Dilemma payoffs; FairBot/PrudentBot pairs are Nash equilibria (`program_equilibrium`) |
| `Optimality.lean` | Paper §5: `no_dominant_agent`, JustBot, `footnote_9` and a counterexample to its last step |
| `Coordination.lean` | Coordination game (paper §7): leaders and followers, `no_universal_coordinator` |

`AiAlignmentTest/` holds concrete match-ups checked by `decide`.

## Build

Lean `v4.35.0`, Mathlib `v4.35.0`, Foundation pinned in `lakefile.toml`.

```
lake build     # the library
lake test      # the regression tests
```
