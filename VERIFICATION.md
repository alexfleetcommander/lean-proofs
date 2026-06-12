# VERIFICATION — per-theorem axiom audit (captured 2026-06-12)

Every headline theorem below was re-audited on 2026-06-12 by building the published files
with the scaffold lake projects and running `#print axioms` via `lake env lean` in the same
environment (`_buildcheck/AxAudit416.lean` / `AxAudit429.lean`; raw logs `ax416.log` / `ax429.log`).
Allowed axiom set: `propext`, `Classical.choice`, `Quot.sound` (Lean’s three standard axioms).
**Result: 57/57 theorems within the allowed set; both projects `lake build` exit 0.**

| Set | Toolchain | Mathlib | Build |
|---|---|---|---|
| 13 proofs (repo root) | `leanprover/lean4:v4.16.0` | `v4.16.0` rev `a6276f4c6097675b1cf5ebd49b1146b735f38c02` | exit 0 (6042 jobs) |
| 3 proofs (`proofs-4.29/`) | `leanprover/lean4:v4.29.0` | `v4.29.0` rev `8a178386ffc0f5fef0b77738bb5449d50efeea95` | exit 0 (8252 jobs) |

> ⚠️ Honest caveat: `SocialChoice/arrow_weak_order.lean` and `SocialChoice/sens_general.lean`
> do **not** build in the repo as published today — they import `ArrowImpossibility` /
> `SensParadox`, modules missing from the repo. The results below hold **with those two modules
> added** (staged in this scaffold). All other 14 files build as published.

## `SocialChoice/arrow_weak_order.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `Arrow.arrow_impossibility` | `[propext, Classical.choice, Quot.sound]` |

## `Probability/aumann_agreement.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `post_average` | `[propext, Classical.choice, Quot.sound]` |
| `aumann_agreement_of_ck_partition` | `[propext, Classical.choice, Quot.sound]` |
| `aumann_agreement` | `[propext, Classical.choice, Quot.sound]` |

## `proofs-4.29/azuma_bounded_increment.lean` — Lean 4.29.0

| Theorem | Axioms |
|---|---|
| `BoundedAzuma.hasCondSubgaussianMGF_of_mem_Icc` | `[propext, Classical.choice, Quot.sound]` |
| `BoundedAzuma.azuma_hoeffding_bounded` | `[propext, Classical.choice, Quot.sound]` |

## `Finance/ftap.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `FTAP.isEMM_of_noArbitrage` | `[propext, Classical.choice, Quot.sound]` |
| `FTAP.ftap_finite` | `[propext, Classical.choice, Quot.sound]` |
| `FTAP.ftap_finite_wrt` | `[propext, Classical.choice, Quot.sound]` |
| `FTAP.risk_neutral_pricing` | `[propext, Classical.choice, Quot.sound]` |
| `FTAP.ftap_multiperiod` | `[propext, Classical.choice, Quot.sound]` |

## `SocialChoice/gibbard_satterthwaite.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `GibbardSatterthwaite.gibbard_satterthwaite` | `[propext, Classical.choice, Quot.sound]` |

## `proofs-4.29/hoeffding.lean` — Lean 4.29.0

| Theorem | Axioms |
|---|---|
| `Hoeffding.hoeffding_inequality` | `[propext, Classical.choice, Quot.sound]` |

## `SocialChoice/mays_theorem.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `Mays.mays_theorem` | `[propext, Classical.choice, Quot.sound]` |
| `Mays.mays_theorem_odd` | `[propext, Classical.choice, Quot.sound]` |

## `SocialChoice/median_voter_theorem.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `MedianVoter.exists_unique_condorcet_winner` | `[propext, Classical.choice, Quot.sound]` |

## `GameTheory/minimax.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `Minimax.saddle_of_pure_guarantees` | `[propext, Classical.choice, Quot.sound]` |
| `Minimax.gRow_le_gCol` | `[propext, Classical.choice, Quot.sound]` |
| `Minimax.exists_row_maximizer` | `[propext, Classical.choice, Quot.sound]` |
| `Minimax.minimax_value_exists_of_saddle` | `[propext, Classical.choice, Quot.sound]` |
| `Minimax.minimax_value_exists_2x2_mixed` | `[propext, Classical.choice, Quot.sound]` |
| `Minimax.minimax_value_exists` | `[propext, Classical.choice, Quot.sound]` |
| `Minimax.minimax_saddle` | `[propext, Classical.choice, Quot.sound]` |

## `MechanismDesign/myerson_satterthwaite.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `MyersonSatterthwaite.Overlapping.no_efficient_BIC_IR_BB` | `[propext, Classical.choice, Quot.sound]` |

## `GameTheory/no_free_lunch.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `NoFreeLunch.totalOtsError_independent` | `[propext, Classical.choice, Quot.sound]` |
| `NoFreeLunch.perXhit_eq_pow` | `[propext, Classical.choice, Quot.sound]` |
| `NoFreeLunch.card_mul_perXhit` | `[propext, Classical.choice, Quot.sound]` |
| `NoFreeLunch.perXmiss_eq` | `[propext, Classical.choice, Quot.sound]` |

## `GameTheory/price_of_anarchy.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `PoA.nash_of_potential_min` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.exists_nash_of_potential` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.PotentialGame.exists_nash` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.smooth_nash_le` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.smooth_nash_le_opt` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.smooth_poa_le` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.smooth_potential_game_nash_le_opt` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.affine_scalar` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.nonempty_rstrat` | `[propext, Quot.sound]` |
| `PoA.erase_deviate` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.rsocial_eq` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.rcost_smooth` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.rcongestion_poa` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.rcost_isPotential` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.rcost_isPotentialGame` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.rcongestion_exists_nash` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.rcongestion_poa_existence` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.w1_opt_pos` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.w1_nash_nonempty` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.w1_poa_le` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.w2_split_nash` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.w2_both_not_nash` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.w2_opt` | `[propext, Classical.choice, Quot.sound]` |
| `PoA.w2_opt_pos` | `[propext, Classical.choice, Quot.sound]` |

## `MechanismDesign/revelation_principle.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `RevelationPrinciple.revelation_principle_DS` | `[propext, Quot.sound]` |

## `SocialChoice/sens_general.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `SensParadox.sens_liberal_paradox` | `[propext, Classical.choice, Quot.sound]` |
| `SensParadox.no_paretian_liberal` | `[propext, Classical.choice, Quot.sound]` |

## `proofs-4.29/v3_7_azumahoeffding_inequality.lean` — Lean 4.29.0

| Theorem | Axioms |
|---|---|
| `AzumaUpstream.azuma_hoeffding_martingale` | `[propext, Classical.choice, Quot.sound]` |

## `MechanismDesign/vcg_mechanism.lean` — Lean 4.16.0

| Theorem | Axioms |
|---|---|
| `VCG.dsic` | `[propext, Classical.choice, Quot.sound]` |

