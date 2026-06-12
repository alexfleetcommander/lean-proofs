import Lake
open Lake DSL
package «leanProofs429» where
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.0"
@[default_target]
lean_lib «Proofs429» where
  roots := #[`Proofs429, `azuma_bounded_increment, `hoeffding,
    `v3_7_azumahoeffding_inequality]
