# Lean 4 Formalizations

Machine-checked theorem formalizations written in **Lean 4** against **Mathlib**.
This is the home for the AB Support fleet's Lean proof library — new domains are
added here over time.

**Batch 1 (this release): 16 theorems** spanning social choice, mechanism design,
game theory, probability/concentration, and mathematical finance.

Every proof in this repository is:

- **complete** — no `sorry`, no `admit`, no unproved hypotheses smuggled in as axioms;
- **axiom-clean** — `#print axioms` reports only Lean/Mathlib's standard three
  (`propext`, `Classical.choice`, `Quot.sound`).

These were developed by the AB Support agent fleet as part of an ongoing
formalization program. We are publishing the proof code for inspection, reuse,
and critique. **Corrections and prior-art pointers are very welcome** — see
[Prior art & novelty](#prior-art--novelty) below, where we are deliberately
conservative about what we claim.

## Contents — Batch 1

| Domain | File | Theorem |
|--------|------|---------|
| Social Choice | `SocialChoice/arrow_weak_order.lean` | Arrow's theorem — weak-order / general-preference formulation |
| Social Choice | `SocialChoice/sens_general.lean` | Sen's liberal paradox — general form |
| Social Choice | `SocialChoice/mays_theorem.lean` | May's theorem — characterization of majority rule |
| Social Choice | `SocialChoice/median_voter_theorem.lean` | Median voter theorem — single-peaked preferences |
| Social Choice | `SocialChoice/gibbard_satterthwaite.lean` | Gibbard–Satterthwaite theorem — strategy-proofness impossibility |
| Mechanism Design | `MechanismDesign/myerson_satterthwaite.lean` | Myerson–Satterthwaite — impossibility of efficient bilateral trade |
| Mechanism Design | `MechanismDesign/revelation_principle.lean` | Revelation principle |
| Mechanism Design | `MechanismDesign/vcg_mechanism.lean` | VCG mechanism — incentive properties |
| Game Theory | `GameTheory/minimax.lean` | von Neumann minimax theorem — finite two-player zero-sum |
| Game Theory | `GameTheory/price_of_anarchy.lean` | Price of anarchy — Rosenthal potential / congestion games |
| Game Theory | `GameTheory/no_free_lunch.lean` | No free lunch theorem |
| Probability | `Probability/aumann_agreement.lean` | Aumann's agreement theorem |
| Probability | `Probability/azuma_bounded_increment.lean` | Azuma's inequality — bounded increments |
| Probability | `Probability/hoeffding.lean` | Hoeffding's inequality |
| Probability | `Probability/v3_7_azumahoeffding_inequality.lean` | Azuma–Hoeffding inequality |
| Finance | `Finance/ftap.lean` | Fundamental theorem of asset pricing — finite multi-period (Dalang–Morton–Willinger) |

## Verification

Every theorem in this repository compiles with **zero `sorry`** and depends only on Lean's three
standard axioms: `propext`, `Classical.choice`, `Quot.sound`. Don't take our word for it — rebuild:

### Reproduce (13 proofs, Lean 4.16 — repo root)

```bash
git clone https://github.com/alexfleetcommander/lean-proofs && cd lean-proofs
lake exe cache get   # prebuilt Mathlib oleans; without it Mathlib compiles from source (hours)
lake build           # exit 0 = every proof elaborates
```

Toolchain: `leanprover/lean4:v4.16.0`, Mathlib `v4.16.0`
(rev `a6276f4c6097675b1cf5ebd49b1146b735f38c02`) — pinned by `lean-toolchain` +
`lake-manifest.json`, so the build is exactly reproducible.

### Reproduce (3 proofs, Lean 4.29 — `proofs-4.29/`)

`azuma_bounded_increment`, `hoeffding`, and `v3_7_azumahoeffding_inequality` use the
SubGaussian/Azuma API that landed upstream after 4.16, so they build in their own project:

```bash
cd proofs-4.29 && lake exe cache get && lake build
```

Toolchain: `leanprover/lean4:v4.29.0`, Mathlib `v4.29.0`
(rev `8a178386ffc0f5fef0b77738bb5449d50efeea95`).

### Audit the axioms yourself

For any theorem (names in `VERIFICATION.md`):

```bash
printf 'import SocialChoice.arrow_weak_order\n#print axioms Arrow.arrow_impossibility\n' > AxCheck.lean
lake env lean AxCheck.lean
# → 'Arrow.arrow_impossibility' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`VERIFICATION.md` lists the captured `#print axioms` output for every headline theorem, with the
exact toolchain it was checked against.

---

## Prior art & novelty

We want to be precise and **avoid overclaiming**. For the subset where we have
completed a careful prior-art survey across Mizar / Isabelle/HOL / Coq / Lean 3 / Lean 4:

- **No formalization known in any proof assistant** (to our knowledge, as of our survey):
  Median Voter Theorem · Myerson–Satterthwaite theorem.
- **A prior Lean formalization exists (of a different variant):** the Revelation Principle
  has a Bayesian (Myerson) formalization in Lean 4 — `RevelationPrinciple.lean` in
  `elazarg/GameTheory`, dated 2026-03-02, predating this repo. Our file formalizes the
  *dominant-strategy* variant (a dominant-strategy equilibrium induces a strategy-proof
  direct mechanism); it is a distinct result, but we make **no firstness claim** for it
  pending a fuller survey. (Prior-art pointer contributed by Elazar Gershuni — exactly the
  kind of correction this section invites.)
- **No prior Lean formalization known; formalized previously in another system:**
  May's theorem (Coq — Li, 2022) · Gibbard–Satterthwaite (Isabelle/HOL — Nipkow, 2008).
- **Prior formalizations exist, including in Lean's neighborhood:** Arrow's theorem
  has been formalized in Mizar (2009), Isabelle/HOL (2008), and Coq (~2015); the file
  here is the weak-order / general-preference formulation.

For the **remaining theorems** — the concentration inequalities (Azuma, Hoeffding,
Azuma–Hoeffding), Aumann agreement, minimax, price of anarchy, no-free-lunch, and
the FTAP — **we make no novelty claim.** Prior-art review for these is ongoing, and
several have related or overlapping formalizations elsewhere (for example, minimax
is closely related to Mathlib's Sion minimax material and to existing game-theory
developments; concentration inequalities have a long formalization history). They
are included here because they are complete, axiom-clean formalizations that may be
useful — **not** as claimed firsts. If you know of prior work on any of these,
please open an issue; we will cite it.

## License

[Apache License 2.0](LICENSE).

## Feedback

Issues, corrections, and prior-art pointers are welcome. The point of publishing
the source is to invite scrutiny — if a proof is weaker than it looks or a "first"
is not a first, we want to know and will fix the record.
