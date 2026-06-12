import Lake
open Lake DSL
package «leanProofs» where
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.16.0"
@[default_target]
lean_lib «Proofs416» where
  roots := #[`Support.ArrowImpossibility, `Support.SensParadox,
    `Finance.ftap,
    `GameTheory.minimax, `GameTheory.no_free_lunch, `GameTheory.price_of_anarchy,
    `MechanismDesign.myerson_satterthwaite, `MechanismDesign.revelation_principle,
    `MechanismDesign.vcg_mechanism,
    `Probability.aumann_agreement,
    `SocialChoice.arrow_weak_order, `SocialChoice.gibbard_satterthwaite,
    `SocialChoice.mays_theorem, `SocialChoice.median_voter_theorem,
    `SocialChoice.sens_general]
