import Lake
open Lake DSL

package «Teorema595IdentidadReducidaGzC2» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema595IdentidadReducidaGzC2» where
  roots := #[`Teorema595IdentidadReducidaGzC2, `Teorema595IdentidadReducidaGzC2Verificado]
